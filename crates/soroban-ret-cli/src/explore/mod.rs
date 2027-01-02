//! `soroban-ret tui`: a terminal explorer that shows a contract's decompiled
//! Rust beside its bytecode.

mod agent;
mod app;
mod chat;
mod chat_ui;
mod command;
pub mod facts;
mod findings;
mod help;
pub mod link;
mod markdown;
mod mention;
pub mod names;
mod overview;
mod page;
pub mod rust_doc;
mod storage;
mod storage_map;
mod theme;
mod ui;
pub mod view;
pub mod wat_doc;
mod wat_words;

use crate::config::portal_key;
use crate::input::{Contract, Say, file_reference};
use crate::portal::{self, Portal};
use crate::rex::Source;
use agent::Agent;
use app::{App, ChatRequest, PortalAnswer, PortalQuestion, PortalRequest};
pub use app::{Decompiled, Known, Update};
use link::Links;
use ratatui::crossterm::clipboard::CopyToClipboard;
use ratatui::crossterm::event::{
    self, DisableBracketedPaste, DisableMouseCapture, EnableBracketedPaste, EnableMouseCapture,
    Event, KeyEventKind, MouseEvent, MouseEventKind,
};
use ratatui::crossterm::execute;
use ratatui::crossterm::terminal::{EnterAlternateScreen, enable_raw_mode};
use rust_doc::RustDoc;
use sha2::{Digest, Sha256};
use std::io::{IsTerminal, stdout};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, TryRecvError, channel};
use std::time::{Duration, Instant};
use theme::Theme;
use view::View;
use wat_doc::WatDoc;

/// How soon a change is written down.
const KEEP_AFTER: Duration = Duration::from_secs(1);

const CHAT_NOT_KEPT: &str = "Another window has saved a newer chat about this contract, so the \
                             chat in this one is not kept";

/// A contract with its bytecode read, which is what can fail, and what was
/// said on the way that the user should still read.
type Opened = (Contract, Arc<WatDoc>, Option<String>);

/// Finds a contract, which may have to be downloaded first.
type Open = dyn Fn(Source) -> Result<Opened, String> + Send + Sync;

/// `open` finds the contract that the user names inside the explorer.
pub fn run(
    contract: Contract,
    open: impl Fn(Source, Say) -> Result<Contract, String> + Send + Sync + 'static,
) -> Result<(), String> {
    if !stdout().is_terminal() || !std::io::stdin().is_terminal() {
        return Err("the explorer needs an interactive terminal".into());
    }
    let wat = Arc::new(WatDoc::new(&contract.wasm)?);
    let open: Arc<Open> = Arc::new(move |source| {
        // Nothing may be printed while the explorer has the screen.
        let note = std::cell::RefCell::new(None);
        let contract = open(source, &|line, matters| {
            if matters {
                *note.borrow_mut() = Some(line.to_string());
            }
        })?;
        let wat = Arc::new(WatDoc::new(&contract.wasm)?);
        Ok((contract, wat, note.into_inner()))
    });
    let detected = Theme::detect();
    let mut terminal = ratatui::try_init().map_err(|e| e.to_string())?;
    // The decompiler turns its own panics into errors, so only a panic in this
    // thread may tear the screen down or print over it.
    let main = std::thread::current().id();
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if std::thread::current().id() == main {
            let _ = execute!(stdout(), DisableMouseCapture, DisableBracketedPaste);
            hook(info);
        }
    }));
    let _ = execute!(stdout(), EnableMouseCapture, EnableBracketedPaste);

    // One contract after another, until the user quits. What is to be said
    // waits for the screen to be given back.
    let mut next = Some((contract, wat, None));
    let mut said = Said::default();
    let mut result = Ok(());
    while let Some(opened) = next.take() {
        match session(&mut terminal, opened, detected, &open, &mut said) {
            Ok(another) => next = another,
            Err(error) => result = Err(error),
        }
    }

    let _ = execute!(stdout(), DisableMouseCapture, DisableBracketedPaste);
    ratatui::restore();
    for line in said.out {
        println!("{line}");
    }
    for line in said.err {
        eprintln!("{line}");
    }
    result
}

/// What to print once the explorer has ended.
#[derive(Default)]
struct Said {
    out: Vec<String>,
    err: Vec<String>,
}

/// Show one contract until the user quits or opens another, which is then
/// returned.
fn session(
    terminal: &mut ratatui::DefaultTerminal,
    (contract, wat, note): Opened,
    detected: Theme,
    open: &Arc<Open>,
    said: &mut Said,
) -> Result<Option<Opened>, String> {
    let mut app = App::new(contract.name, contract.rust_file, wat.clone());
    app.message = note;
    let hash: String = (Sha256::digest(&contract.wasm).iter())
        .map(|byte| format!("{byte:02x}"))
        .collect();
    let folder = folder();
    let view_file = folder.join("view.json");
    // Conversations with agents run in this folder, and are kept in it.
    let chats = folder.join("chats");
    let chat_file = chats.join(format!("{hash}.json"));
    app.hash = hash.clone();
    app.agent_setup.folder = chats;
    let (mut chat_file, chat) = view::Shared::load(chat_file);
    app.chat.said = chat;
    {
        let mut view = View::load(&view_file);
        if let Some(source) = contract.source {
            // Now, since a terminal that is closed ends the explorer at once.
            view.opened(source);
            let _ = view::save(&view_file, &view);
        }
        (app.wrap, app.shown, app.chat.shown) = (view.wrap, view.shown, view.chat);
        app.colors = view.colors;
        if let Some(place) = view.place(&hash) {
            app.resume(place.clone());
        }
    }
    // An agent's tools read the very code that is shown: the network may have
    // newer code, and a local file can be built again.
    let copy = folder.join("contracts").join(format!("{hash}.wasm"));
    if let Err(error) = view::write(&copy, &contract.wasm) {
        let copy = copy.display();
        app.message = Some(format!(
            "An agent cannot read this contract: saving {copy} failed: {error}"
        ));
    }
    app.reference = file_reference(&copy);

    let mut chat_is_kept = true;
    let mut keep = |app: &mut App| {
        // Read again: another explorer may have saved since.
        let mut view = View::load(&view_file);
        (view.wrap, view.shown, view.chat) = (app.wrap, app.shown, app.chat.shown);
        view.colors = app.colors;
        view.set_place(hash.clone(), app.place());
        let saved = view::save(&view_file, &view);
        let is_kept = chat_file.save(&app.chat.said)?;
        if chat_is_kept && !is_kept {
            app.message = Some(CHAT_NOT_KEPT.into());
        }
        chat_is_kept = is_kept;
        saved.map(|()| is_kept)
    };

    app.detected = detected;
    let (send, updates) = channel();
    let lookups = send.clone();
    if let Some(deployed) = contract.unchecked {
        app.checking = true;
        let updates = send.clone();
        std::thread::spawn(move || {
            let _ = updates.send(Update::Upgraded(deployed.is_upgraded()));
        });
    }
    let result = decompile(contract.wasm, wat, move |update| {
        let _ = send.send(update);
    })
    .and_then(|()| event_loop(terminal, &mut app, &updates, &lookups, &mut keep, open));

    app.chat.end();
    if let Some(path) = &app.saved {
        said.out.push(format!("Saved the Rust to {path}"));
    }
    match keep(&mut app) {
        Ok(true) => {}
        Ok(false) => said.err.push(CHAT_NOT_KEPT.into()),
        Err(error) => {
            let folder = folder.display();
            said.err
                .push(format!("Could not save the view in {folder}: {error}"));
        }
    }
    result
}

/// Where the view and the conversations are kept.
fn folder() -> std::path::PathBuf {
    view::folder().unwrap_or_else(|| std::env::temp_dir().join("soroban-ret"))
}

/// What was opened in the explorer lately, the latest first.
pub fn recent_contracts() -> Vec<Source> {
    View::load(&folder().join("view.json")).recent
}

/// Ask the Security Portal without holding up the screen.
fn look_up(request: PortalRequest, updates: Sender<Update>) {
    std::thread::spawn(move || {
        let ask = || {
            let key = portal_key()
                .ok_or("To search the Security Portal, save your API key: type :portal key")?;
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

/// Put a question to an agent without holding up the screen.
fn converse(app: &mut App, mut request: ChatRequest, updates: Sender<Update>) {
    if let Some(known) = app.known.take() {
        let file = app.agent_setup.folder.join("known").join(&app.hash);
        // Without it, the agent's tools decompile the contract themselves.
        app.agent_setup.known = view::save(&file, &known).ok().map(|()| file);
        request.turn.setup = app.agent_setup.clone();
    }
    std::thread::spawn(move || {
        agent::converse(&request.turn, &request.running, |event| {
            let _ = updates.send(Update::Chat {
                turn: request.number,
                event,
            });
        });
    });
}

/// Leave the explorer's screen for something that uses the terminal itself,
/// and come back when it is done.
fn outside<T>(
    terminal: &mut ratatui::DefaultTerminal,
    run: impl FnOnce() -> T,
) -> Result<T, String> {
    let _ = execute!(stdout(), DisableMouseCapture, DisableBracketedPaste);
    ratatui::restore();
    let result = run();
    enable_raw_mode().map_err(|e| e.to_string())?;
    execute!(
        stdout(),
        EnterAlternateScreen,
        EnableMouseCapture,
        EnableBracketedPaste
    )
    .map_err(|e| e.to_string())?;
    terminal.clear().map_err(|e| e.to_string())?;
    Ok(result)
}

/// Give the terminal to an agent, and take it back when the user leaves it.
fn run_agent(
    terminal: &mut ratatui::DefaultTerminal,
    app: &mut App,
    (agent, session): (Agent, String),
) -> Result<(), String> {
    let result = outside(terminal, || agent::open(agent, &session, &app.agent_setup))?;
    app.message = Some(match result {
        Ok(()) => format!("Back from {}", agent.name()),
        Err(error) => error,
    });
    Ok(())
}

/// Save the Security Portal's API key that was typed, or forget the saved one.
fn turn_portal(app: &mut App, key: Option<String>) {
    let result = match &key {
        Some(key) => crate::config::store_portal_key(key).map(|_| true),
        None if crate::config::portal_key_is_set() => Err(format!(
            "The key comes from the variable {}: unset it to turn the portal off",
            crate::config::PORTAL_KEY_VARIABLE
        )),
        None => crate::config::remove_portal_key(),
    };
    app.portal_key_done(key.is_some(), result);
}

/// Keep the choice, and to turn Raven on, give the terminal to the agent for
/// the sign-in in the browser.
fn turn_raven(
    terminal: &mut ratatui::DefaultTerminal,
    app: &mut App,
    on: bool,
) -> Result<(), String> {
    let agent = app.chat.said.agent;
    if let Err(error) = crate::config::set_raven(on) {
        app.raven_done(on, Err(error));
        return Ok(());
    }
    if !on {
        app.raven_done(on, Ok(agent.unwrap_or(Agent::Claude)));
        return Ok(());
    }
    let result = outside(terminal, || {
        println!(
            "Signing in to Stellar Raven. In Claude Code, choose {} in the list, then \
             Authenticate; afterwards leave with /exit. Codex opens the browser by itself.\n",
            agent::RAVEN_NAME
        );
        agent::sign_in_raven(agent, &app.agent_setup)
    })?;
    app.raven_done(on, result);
    Ok(())
}

/// Decompile in the background: a large contract can take a while, and its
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
            // Whatever goes wrong, the explorer must not wait for ever.
            let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                match soroban_ret::decompile_with_options(&wasm, &options) {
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
                }
            }));
            let failed = |_| Update::Failed("an internal error in soroban-ret".into());
            report(done.unwrap_or_else(failed));
        })
        .map(|_| ())
        .map_err(|e| e.to_string())
}

fn event_loop(
    terminal: &mut ratatui::DefaultTerminal,
    app: &mut App,
    updates: &Receiver<Update>,
    lookups: &Sender<Update>,
    keep: &mut impl FnMut(&mut App) -> std::io::Result<bool>,
    open: &Arc<Open>,
) -> Result<Option<Opened>, String> {
    // Since when there is something to keep. It is not left until the end,
    // because closing the terminal's window ends the explorer at once.
    let mut changed: Option<Instant> = None;
    let mut opening: Option<Receiver<Result<Opened, String>>> = None;
    let mut found: Option<Result<Opened, String>> = None;
    while !app.quit {
        while let Ok(update) = updates.try_recv() {
            app.update(update);
            changed.get_or_insert_with(Instant::now);
        }
        if changed.is_some_and(|since| since.elapsed() >= KEEP_AFTER) {
            changed = None;
            // A failure is reported at the end, where the user can read it.
            let _ = keep(app);
        }
        if let Some(source) = app.load_request.take() {
            // Finding it can take a while over the network, and this contract
            // can be read meanwhile.
            app.opening = Some(source.input.clone());
            let (send, receive) = channel();
            let open = open.clone();
            std::thread::spawn(move || {
                let _ = send.send(open(source));
            });
            (opening, found) = (Some(receive), None);
        }
        if let Some(request) = app.full_request.take() {
            run_agent(terminal, app, request)?;
        }
        if let Some(key) = app.portal_key_request.take() {
            turn_portal(app, key);
        }
        if let Some(on) = app.raven_request.take() {
            turn_raven(terminal, app, on)?;
        }
        if let Some(request) = app.portal_request.take() {
            look_up(request, lookups.clone());
        }
        if let Some(request) = app.chat_request.take() {
            converse(app, request, lookups.clone());
        }
        // After the requests above: what the user has just asked for here comes
        // before the other contract, and may make it wait.
        if app.opening.is_none() {
            // The user stopped it.
            (opening, found) = (None, None);
        }
        if let Some(receive) = &opening {
            found = match receive.try_recv() {
                Ok(answer) => Some(answer),
                Err(TryRecvError::Disconnected) => Some(Err("an internal error".into())),
                Err(TryRecvError::Empty) => None,
            };
            if found.is_some() {
                opening = None;
            }
        }
        app.is_found = matches!(found, Some(Ok(_)));
        match found.take() {
            Some(Ok(opened)) if !app.is_busy() => return Ok(Some(opened)),
            Some(Err(error)) if !app.is_typing() => app.not_opened(&error),
            waits => found = waits,
        }
        if app.chat.shown && !app.chat.account_asked {
            app.chat.account_asked = true;
            app.chat.account_pending = true;
            let (agent, updates) = (app.chat.said.agent, lookups.clone());
            let folder = app.agent_setup.folder.clone();
            std::thread::spawn(move || {
                let _ = updates.send(Update::Account(agent::account(agent, &folder)));
            });
        }
        if let Some(text) = app.copy_request.take() {
            let _ = execute!(stdout(), CopyToClipboard::to_clipboard_from(text));
        }
        terminal
            .draw(|frame| ui::draw(frame, app))
            .map_err(|e| e.to_string())?;
        // Wake up without input only for a result or to keep a change.
        let wait = match changed {
            _ if app.is_waiting() => Duration::from_millis(100),
            Some(since) => KEEP_AFTER.saturating_sub(since.elapsed()),
            None => Duration::from_secs(60),
        };
        if !event::poll(wait).map_err(|e| e.to_string())? {
            continue;
        }
        // Take everything that is waiting, so that a held key or a fast scroll
        // does not lag behind the drawing.
        loop {
            let event = event::read().map_err(|e| e.to_string())?;
            // The mouse only passing over changes nothing that is kept.
            let moved = |mouse: &MouseEvent| mouse.kind == MouseEventKind::Moved;
            if !matches!(&event, Event::Mouse(mouse) if moved(mouse)) {
                changed.get_or_insert_with(Instant::now);
            }
            match event {
                Event::Key(key) if key.kind != KeyEventKind::Release => app.key(key),
                Event::Mouse(mouse) => app.mouse(mouse),
                Event::Paste(text) => app.paste(&text),
                _ => {}
            }
            if app.quit
                || app.load_request.is_some()
                || app.full_request.is_some()
                || app.raven_request.is_some()
                || app.portal_key_request.is_some()
                || app.chat_request.is_some()
                || app.portal_request.is_some()
                || !event::poll(Duration::ZERO).map_err(|e| e.to_string())?
            {
                break;
            }
        }
    }
    Ok(None)
}
