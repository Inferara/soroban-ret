//! `soroban-ret tui`: a terminal explorer that shows a contract's decompiled
//! Rust beside its bytecode.

mod agent;
mod app;
mod command;
pub mod link;
pub mod rust_doc;
mod ui;
mod view;
pub mod wat_doc;

use crate::config::portal_key;
use crate::input::{Contract, file_reference};
use crate::portal::{self, Portal};
use app::{App, PortalAnswer, PortalQuestion, PortalRequest};
pub use app::{Decompiled, Update};
use link::Links;
use ratatui::crossterm::event::{
    self, DisableMouseCapture, EnableMouseCapture, Event, KeyEventKind,
};
use ratatui::crossterm::execute;
use ratatui::crossterm::terminal::{EnterAlternateScreen, enable_raw_mode};
use rust_doc::RustDoc;
use sha2::{Digest, Sha256};
use std::io::{IsTerminal, stdout};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::time::Duration;
use view::View;
use wat_doc::WatDoc;

pub fn run(contract: Contract) -> Result<(), String> {
    if !stdout().is_terminal() || !std::io::stdin().is_terminal() {
        return Err("the explorer needs an interactive terminal".into());
    }
    let wat = Arc::new(WatDoc::new(&contract.wasm)?);
    let mut app = App::new(contract.name, contract.rust_file, wat.clone());
    let hash: String = (Sha256::digest(&contract.wasm).iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let view_file = view::file();
    if let Some(file) = &view_file {
        let view = View::load(file);
        (app.wrap, app.shown) = (view.wrap, view.shown);
        if let Some(place) = view.place(&hash) {
            app.resume(place.clone());
        }
    }
    app.reference = match contract.reference {
        Some(reference) => reference,
        None => keep_copy(&contract.wasm, &hash)?,
    };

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
    let lookups = send.clone();
    let result = decompile(contract.wasm, wat, move |update| {
        let _ = send.send(update);
    })
    .and_then(|()| event_loop(&mut terminal, &mut app, &updates, &lookups));

    let _ = execute!(stdout(), DisableMouseCapture);
    ratatui::restore();
    if let Some(path) = &app.saved {
        println!("Saved the Rust to {path}");
    }
    result?;
    if let Some(file) = view_file {
        // Read again: another explorer may have closed since.
        let mut view = View::load(&file);
        (view.wrap, view.shown) = (app.wrap, app.shown);
        view.set_place(hash, app.place());
        if let Err(error) = view.save(&file) {
            eprintln!("Could not save the view to {}: {error}", file.display());
        }
    }
    Ok(())
}

/// Save a contract that an agent's tools could not download by themselves.
fn keep_copy(wasm: &[u8], hash: &str) -> Result<String, String> {
    let path = std::env::temp_dir().join(format!("soroban-ret-{}.wasm", &hash[..16]));
    std::fs::write(&path, wasm).map_err(|e| format!("saving {}: {e}", path.display()))?;
    Ok(file_reference(&path))
}

/// Ask the Security Portal without holding up the screen.
fn look_up(request: PortalRequest, updates: Sender<Update>) {
    std::thread::spawn(move || {
        let ask = || {
            let key = portal_key().ok_or(
                "To search the Security Portal, save your API key: quit and run \
                 `soroban-ret portal-key`",
            )?;
            let portal = Portal {
                url: portal::URL.into(),
                key,
            };
            Ok(match request.question {
                PortalQuestion::Search(query) => PortalAnswer::Findings {
                    page: portal.search(&query)?,
                    query,
                },
                PortalQuestion::Finding(id) => PortalAnswer::Finding(portal.finding(id)?.into()),
            })
        };
        let _ = updates.send(Update::Portal {
            number: request.number,
            answer: ask(),
        });
    });
}

/// Give the terminal to an agent, and take it back when the user leaves it.
fn run_agent(
    terminal: &mut ratatui::DefaultTerminal,
    app: &mut App,
    request: app::AgentRequest,
) -> Result<(), String> {
    let _ = execute!(stdout(), DisableMouseCapture);
    ratatui::restore();
    let result = agent::run(request.agent, &request.prompt);
    enable_raw_mode().map_err(|e| e.to_string())?;
    execute!(stdout(), EnterAlternateScreen, EnableMouseCapture).map_err(|e| e.to_string())?;
    terminal.clear().map_err(|e| e.to_string())?;
    app.message = Some(match result {
        Ok(agent) => {
            app.agent = Some(agent);
            format!("Back from {}", agent.name())
        }
        Err(error) => error,
    });
    Ok(())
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
    lookups: &Sender<Update>,
) -> Result<(), String> {
    while !app.quit {
        while let Ok(update) = updates.try_recv() {
            app.update(update);
        }
        if let Some(request) = app.agent_request.take() {
            run_agent(terminal, app, request)?;
        }
        if let Some(request) = app.portal_request.take() {
            look_up(request, lookups.clone());
        }
        terminal
            .draw(|frame| ui::draw(frame, app))
            .map_err(|e| e.to_string())?;
        // Wake up without input only while there is a result to wait for.
        let wait = Duration::from_millis(if app.is_waiting() { 100 } else { 60_000 });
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
            if app.quit
                || app.agent_request.is_some()
                || app.portal_request.is_some()
                || !event::poll(Duration::ZERO).map_err(|e| e.to_string())?
            {
                break;
            }
        }
    }
    Ok(())
}
