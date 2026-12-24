//! `soroban-ret tui`: a terminal explorer that shows a contract's decompiled
//! Rust beside its bytecode.

mod app;
mod command;
pub mod link;
pub mod rust_doc;
mod ui;
pub mod wat_doc;

use crate::input::Contract;
use app::App;
pub use app::{Decompiled, Update};
use link::Links;
use ratatui::crossterm::event::{
    self, DisableMouseCapture, EnableMouseCapture, Event, KeyEventKind,
};
use ratatui::crossterm::execute;
use rust_doc::RustDoc;
use std::io::{IsTerminal, stdout};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;
use wat_doc::WatDoc;

pub fn run(contract: Contract) -> Result<(), String> {
    if !stdout().is_terminal() || !std::io::stdin().is_terminal() {
        return Err("the explorer needs an interactive terminal".into());
    }
    let wat = Arc::new(WatDoc::new(&contract.wasm)?);
    let mut app = App::new(contract.name, contract.rust_file, wat.clone());

    let mut terminal = ratatui::try_init().map_err(|e| e.to_string())?;
    // The decompiler turns its own panics into errors, so only a panic in this
    // thread may tear the screen down or print over it.
    let main = std::thread::current().id();
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if std::thread::current().id() == main {
            let _ = execute!(stdout(), DisableMouseCapture);
            hook(info);
        }
    }));
    let _ = execute!(stdout(), EnableMouseCapture);

    let (send, updates) = channel();
    let result = decompile(contract.wasm, wat, move |update| {
        let _ = send.send(update);
    })
    .and_then(|()| event_loop(&mut terminal, &mut app, &updates));

    let _ = execute!(stdout(), DisableMouseCapture);
    ratatui::restore();
    if let Some(path) = &app.saved {
        println!("Saved the Rust to {path}");
    }
    result
}

/// Decompile in the background: a large contract can take minutes, and its
/// bytecode and signatures can be read meanwhile.
pub fn decompile(
    wasm: Vec<u8>,
    wat: Arc<WatDoc>,
    report: impl Fn(Update) + Send + 'static,
) -> Result<(), String> {
    std::thread::Builder::new()
        .name("decompile".into())
        // The lifter recurses as deep as a contract's blocks nest.
        .stack_size(64 * 1024 * 1024)
        .spawn(move || {
            let mut options = soroban_ret::DecompileOptions::default();
            options.spec_only = true;
            if let Ok(result) = soroban_ret::decompile_with_options(&wasm, &options) {
                report(Update::Signatures(RustDoc::new(result.source)));
            }
            options.spec_only = false;
            report(match soroban_ret::decompile_with_options(&wasm, &options) {
                Ok(result) => {
                    let rust = RustDoc::new(result.source);
                    let links = Links::new(&rust, &wat);
                    Update::Done(Box::new(Decompiled {
                        rust,
                        links,
                        recovery: result.recovery,
                        sdk_version: result.sdk_version,
                        interfaces: result.standard_interfaces,
                    }))
                }
                Err(e) => Update::Failed(e.to_string()),
            });
        })
        .map(|_| ())
        .map_err(|e| e.to_string())
}

fn event_loop(
    terminal: &mut ratatui::DefaultTerminal,
    app: &mut App,
    updates: &Receiver<Update>,
) -> Result<(), String> {
    while !app.quit {
        while let Ok(update) = updates.try_recv() {
            app.update(update);
        }
        terminal
            .draw(|frame| ui::draw(frame, app))
            .map_err(|e| e.to_string())?;
        // Wake up without input only while there is a result to wait for.
        let wait = Duration::from_millis(if app.is_loading() { 100 } else { 60_000 });
        if !event::poll(wait).map_err(|e| e.to_string())? {
            continue;
        }
        // Take everything that is waiting, so that a held key or a fast scroll
        // does not lag behind the drawing.
        loop {
            match event::read().map_err(|e| e.to_string())? {
                Event::Key(key) if key.kind != KeyEventKind::Release => app.key(key),
                Event::Mouse(mouse) => app.mouse(mouse),
                _ => {}
            }
            if app.quit || !event::poll(Duration::ZERO).map_err(|e| e.to_string())? {
                break;
            }
        }
    }
    Ok(())
}
