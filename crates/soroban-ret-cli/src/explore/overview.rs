//! "About this contract": what it is, which functions to read first, and what
//! each of them does.

use super::app::{App, State};
use super::facts::{Effect, Facts};
use super::link::Durability;
use super::page::{self, Page};
use super::storage::{self, Access};
use super::storage_map::{WRITE, kind_color};
use super::theme;
use ratatui::style::{Color, Style, Stylize};
use ratatui::text::Span;

/// Where the values of the facts at the top begin.
const VALUE_AT: usize = 13;

fn effect_style(effect: Effect) -> Style {
    match effect {
        Effect::Authorizes => Style::new().green(),
        Effect::Upgrades => Style::new().red().bold(),
        Effect::Writes => Style::new().fg(WRITE),
        Effect::CallsOut | Effect::Deploys | Effect::Uploads | Effect::Unseen => {
            Style::new().yellow()
        }
        Effect::Events => Style::new().cyan(),
        Effect::Nothing => Style::new().dim(),
    }
}

/// Whether it changes the contract without requiring authorization itself.
/// Only deploying the contract runs its constructor.
fn is_open(name: &str, facts: &Facts) -> bool {
    name != "__constructor" && facts.changes_itself() && !facts.authorizes
}

/// A function's name. An export can have any text as its name, also none.
fn shown(name: &str) -> String {
    if name.is_empty() || name.contains(char::is_control) {
        format!("{name:?}")
    } else {
        name.into()
    }
}

fn list(names: &[&str], style: Style) -> Vec<Span<'static>> {
    let mut spans = Vec::new();
    for (i, name) in names.iter().enumerate() {
        if i > 0 {
            spans.push(Span::from(", ").dim());
        }
        spans.push(Span::styled(shown(name), style));
    }
    spans
}

pub fn page(app: &App) -> Page {
    let mut page = Page::default();
    page.wide = true;
    what_it_is(app, &mut page);
    let facts: Vec<(&str, Option<Facts>)> = (app.items.iter())
        .map(|item| (item.name.as_str(), app.facts(&item.name)))
        .collect();
    first_to_read(&facts, &mut page);
    functions(app, &facts, &mut page);
    stored(app, &facts, &mut page);

    page.heading("HOW FAR TO TRUST THIS", Vec::new());
    page.prose(
        "What each function does is read from the bytecode, not from the recovered Rust. So what \
         is named here is in the code that the function can run, though it may sit behind a \
         condition. And a write, a call to another contract, a deployment or a change of code \
         that is not named is not there, with two exceptions: what another contract does or \
         requires when it is called, and a call that could not be followed, which is said where \
         it happens.\n\n\
         The storage list is read from the recovered Rust, so it is as complete as the Rust is: \
         an entry can be missing or without a name where the Rust has gaps.",
    );

    page.heading("WORDS", Vec::new());
    for (word, style, meaning) in [
        (
            "requires authorization",
            effect_style(Effect::Authorizes),
            "the call fails unless an address signs it; the Rust shows which",
        ),
        (
            "instance storage",
            Style::new().fg(kind_color(Durability::Instance)),
            "kept with the contract itself: settings, such as the admin",
        ),
        (
            "persistent storage",
            Style::new().fg(kind_color(Durability::Persistent)),
            "kept until it is removed: balances, positions",
        ),
        (
            "temporary storage",
            Style::new().fg(kind_color(Durability::Temporary)),
            "gone after a while by itself: allowances, price quotes",
        ),
    ] {
        let word = Span::styled(format!("{word:<24}"), style);
        page.row(24, vec![word, Span::from(meaning)]);
    }
    page
}

fn what_it_is(app: &App, page: &mut Page) {
    let mut fact = |name: &str, mut value: Vec<Span<'static>>| {
        value.insert(0, Span::from(format!("{name:<VALUE_AT$}")).dim());
        page.row(VALUE_AT, value);
    };
    let text = |value: &str| vec![Span::from(value.to_string())];
    fact("Contract", vec![Span::from(app.name.clone()).bold()]);
    fact("Code hash", text(&app.hash));
    fact("Size", text(&format!("{} bytes", app.wat_doc.size)));
    if let Some(known) = &app.known {
        let sdk = known.sdk_version.as_deref().unwrap_or("not recorded");
        fact("soroban-sdk", text(sdk.split('#').next().unwrap_or(sdk)));
        if !known.interfaces.is_empty() {
            fact("Implements", text(&known.interfaces.join(", ")));
        }
    }
    match (&app.state, &app.summary) {
        (State::Loading { .. }, _) => fact("Recovered", text("still decompiling")),
        (State::Failed(error), _) => {
            fact(
                "Recovered",
                vec![Span::from(format!("nothing: {error}")).red()],
            );
        }
        (State::Ready, Some(summary)) => {
            fact("Recovered", text(summary));
            // A block for each function, in the colors of the list of them, or
            // for several where there are many.
            let mut statuses: Vec<(u8, Color)> = (app.items.iter())
                .filter_map(|item| item.recovery.as_ref())
                .map(|r| match r.status {
                    status if status.is_fully_recovered() => (0, Color::Green),
                    status if status.is_lost() => (2, Color::Red),
                    _ => (1, Color::Yellow),
                })
                .collect();
            statuses.sort_by_key(|(order, _)| *order);
            let each = statuses.len().div_ceil(60).max(1);
            let blocks = (statuses.chunk_by(|a, b| a == b))
                .map(|same| Span::from("■".repeat(same.len().div_ceil(each))).fg(same[0].1));
            fact("", blocks.collect());
        }
        (State::Ready, None) => {}
    }
}

/// The functions that stand out, by what makes them do so.
fn first_to_read(facts: &[(&str, Option<Facts>)], page: &mut Page) {
    let names = |wanted: &dyn Fn(&str, &Facts) -> bool| -> Vec<&str> {
        (facts.iter())
            .filter(|(name, _)| *name != "__constructor")
            .filter(|(name, facts)| facts.as_ref().is_some_and(|f| wanted(name, f)))
            .map(|(name, _)| *name)
            .collect()
    };
    let groups = [
        (
            Span::from("!").red().bold(),
            "Can replace the contract's code",
            names(&|_, f| f.upgrades),
            "",
        ),
        (
            Span::from("!").yellow().bold(),
            "Change this contract's data or code without requiring authorization",
            names(&is_open),
            "Often meant, as for a one-time setup or a step anyone may take.",
        ),
        (
            Span::from("?").yellow().bold(),
            "May do more than is seen here, without requiring authorization",
            names(&|_, f| f.may_do_more() && !f.changes_itself() && !f.authorizes),
            "They make a call that could not be followed. Nothing shows that they change anything.",
        ),
        (
            Span::from("?").yellow().bold(),
            "Only call other contracts, without requiring authorization themselves",
            names(&|_, f| f.calls_out && !f.changes_itself() && !f.may_do_more() && !f.authorizes),
            "The contract that is called may require it.",
        ),
    ];
    let mut groups = groups
        .into_iter()
        .filter(|(_, _, names, _)| !names.is_empty());
    let Some(first) = groups.next() else {
        return;
    };
    page.heading("READ THESE FIRST", Vec::new());
    for (mark, title, names, note) in std::iter::once(first).chain(groups) {
        page.row(2, vec![mark, Span::from(format!(" {title}")).bold()]);
        let mut row = vec![Span::from("    ")];
        row.extend(list(&names, Style::new().fg(theme::CALL)));
        page.row(4, row);
        if !note.is_empty() {
            page.row(4, vec![Span::from(format!("    {note}")).dim()]);
        }
    }
}

fn functions(app: &App, facts: &[(&str, Option<Facts>)], page: &mut Page) {
    let harmless = |facts: &Option<Facts>| facts.as_ref().is_some_and(|f| !f.changes());
    for (title, quiet) in [
        ("FUNCTIONS THAT CAN CHANGE SOMETHING", false),
        ("FUNCTIONS THAT CHANGE NOTHING", true),
    ] {
        let listed: Vec<_> = (facts.iter())
            .filter(|(_, facts)| harmless(facts) == quiet)
            .collect();
        if listed.is_empty() {
            continue;
        }
        page.heading(title, vec![Span::from(listed.len().to_string()).dim()]);
        for (name, facts) in listed {
            let open = facts.as_ref().is_some_and(|f| is_open(name, f));
            let mark = match facts {
                Some(f) if f.upgrades => Span::from("! ").red().bold(),
                _ if open => Span::from("! ").yellow().bold(),
                _ => Span::from("  "),
            };
            // A long one goes on under its first argument.
            let mut row = vec![mark];
            let signature = app.signature(name);
            if signature == **name {
                row.push(Span::from(shown(name)).fg(theme::CALL).bold());
            } else {
                row.extend(page::signature(&signature));
            }
            page.row(name.chars().count() + 3, row);

            let mut effects: Vec<(Style, String)> = match facts {
                Some(facts) => (facts.effects().into_iter())
                    .filter(|(effect, _)| *effect != Effect::Nothing)
                    .map(|(effect, phrase)| (effect_style(effect), phrase))
                    .collect(),
                None => vec![(Style::new().yellow(), "too many host calls to tell".into())],
            };
            if open {
                effects.push((Style::new().yellow(), "requires no authorization".into()));
            }
            if effects.is_empty() {
                continue;
            }
            let mut row = vec![Span::from("      ")];
            for (i, (style, phrase)) in effects.into_iter().enumerate() {
                if i > 0 {
                    row.push(Span::from(page::tied(" ·")).dim());
                    row.push(Span::from(" "));
                }
                // A long one may go on below, and a short one stays whole.
                let short = phrase.chars().count() <= 32;
                let phrase = if short { page::tied(&phrase) } else { phrase };
                row.push(Span::styled(phrase, style));
            }
            page.row(6, row);
        }
    }
}

fn stored(app: &App, facts: &[(&str, Option<Facts>)], page: &mut Page) {
    let uses = app.storage();
    if !uses.is_empty() {
        let note = ["press ", " s ", " for the map"];
        let [before, key, after] = note.map(Span::from);
        let key = key.bg(theme::KEY).bold();
        page.heading("STORAGE", vec![before.dim(), key, after.dim()]);
    }
    let mut entries: Vec<(&str, Durability)> = uses.iter().map(|u| (&*u.key, u.kind)).collect();
    entries.dedup();
    let longest = entries.iter().map(|(key, _)| key.chars().count()).max();
    let longest = longest.unwrap_or(0).min(40);
    for (key, kind) in entries {
        // The Rust may lack a use: its key or its function was not recovered.
        let by = |act: &str, done: &str, color: Color, wanted: &dyn Fn(Access) -> bool| {
            let mut names: Vec<&str> = (uses.iter())
                .filter(|u| (&*u.key, u.kind) == (key, kind) && wanted(u.access))
                .map(|u| u.function.as_str())
                .collect();
            names.sort();
            names.dedup();
            if names.is_empty() {
                return vec![Span::from(format!("no {act} found in the Rust")).yellow()];
            }
            let mut spans = vec![Span::from(format!("{done} by ")).fg(color)];
            match names.len() {
                1..=4 => spans.extend(list(&names, Style::new())),
                n => spans.push(Span::from(format!("{n} functions"))),
            }
            spans
        };
        let color = Style::new().fg(kind_color(kind));
        page.row(
            2,
            vec![
                Span::styled("▌ ", color),
                Span::from(format!("{key:<longest$}  ")).bold(),
                Span::styled(storage::kind_name(kind), color),
            ],
        );
        let mut users = vec![Span::from("      ")];
        users.extend(by("write", "written", WRITE, &|access| {
            access != Access::Read
        }));
        users.push(Span::from(" · ").dim());
        users.extend(by("read", "read", theme::CALL, &|access| {
            access == Access::Read
        }));
        page.row(6, users);
    }
    // The bytecode shows every write, so it tells where the list is short.
    let mut missing = Vec::new();
    for (name, facts) in facts {
        let written: Vec<Durability> = app.written(name).collect();
        let kinds = facts.iter().flat_map(|f| f.writes.iter().flatten());
        for kind in kinds.filter(|kind| !written.contains(kind)) {
            missing.push(format!("{name} ({})", storage::kind_name(*kind)));
        }
        if facts.as_ref().is_some_and(|f| f.writes.contains(&None)) {
            missing.push(format!("{name} (kind not shown)"));
        }
    }
    if !missing.is_empty() && matches!(app.state, State::Ready) {
        page.blank();
        let title = "Writes that are in the bytecode but not in the list above, because the Rust \
                     lacks them:";
        page.row(0, vec![Span::from(title).yellow()]);
        page.row(4, vec![Span::from(format!("    {}", missing.join(", ")))]);
    }
}
