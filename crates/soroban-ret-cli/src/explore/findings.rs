//! How audit findings from the Security Portal are drawn: a list with a
//! colored severity, and one finding with its Markdown laid out.

use super::markdown::Layout;
use crate::portal::Finding;
use ratatui::style::{Color, Style, Stylize};
use ratatui::text::{Line, Span};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

/// A severity as a label of fixed width, in its color.
fn severity(name: &str) -> Span<'static> {
    let label = format!(" {:<8} ", clip(&name.to_lowercase(), 8));
    let style = match name.to_lowercase().as_str() {
        "critical" => Style::new().fg(Color::Red).bold().reversed(),
        "high" => Style::new().fg(Color::Red).bold(),
        "medium" => Style::new().fg(Color::Yellow).bold(),
        "low" => Style::new().fg(Color::Green),
        _ => Style::new().dim(),
    };
    Span::styled(label, style)
}

/// `text` in at most `width` columns, with a mark where it was cut.
pub fn clip(text: &str, width: usize) -> String {
    if text.width() <= width {
        return text.to_string();
    }
    if width == 0 {
        return String::new();
    }
    let mut out = String::new();
    for c in text.chars() {
        if out.width() + c.width().unwrap_or(0) + 1 > width {
            break;
        }
        out.push(c);
    }
    out.trim_end().to_string() + "…"
}

/// A row of the list: severity, title, and whose code it is in at the right.
pub fn row(finding: &Finding, width: usize, who_width: usize) -> Line<'static> {
    let who = clip(&finding.who(), who_width);
    let room = width.saturating_sub(10 + 2 + who_width + 2);
    let title = clip(finding.title(), room);
    let gap = room.saturating_sub(title.width()) + 2;
    Line::from(vec![
        severity(finding.severity()),
        Span::from(" "),
        Span::from(title),
        Span::from(" ".repeat(gap)),
        Span::from(format!(
            "{who}{}",
            " ".repeat(who_width.saturating_sub(who.width()))
        ))
        .cyan(),
        // To the edge, so that the chosen row is marked over its whole width.
        Span::from(" ".repeat(width.saturating_sub(10 + 1 + room + 2 + who_width))),
    ])
}

/// The width of the column that names the protocol.
pub fn who_width(findings: &[Finding], width: usize) -> usize {
    let longest = findings.iter().map(|f| f.who().width()).max().unwrap_or(0);
    longest.min(width / 4).max(8)
}

/// One finding, as lines of at most `width` columns.
pub fn detail(finding: &Finding, width: usize) -> Vec<Line<'static>> {
    let layout = Layout {
        width,
        functions: &[],
        places: false,
    };
    let mut lines: Vec<Line> = (layout.plain(finding.title(), Style::new().bold()))
        .into_iter()
        .map(|row| row.line)
        .collect();
    lines.push(Line::default());
    let mut label = severity(finding.severity());
    label.content = format!(" {} ", label.content.trim()).into();
    let mut facts = vec![label];
    for fact in finding.facts() {
        facts.push(Span::from("  ·  ").dim());
        facts.push(Span::from(fact));
    }
    lines.push(Line::from(facts));
    for (label, link) in finding.links() {
        // All of it, over as many rows as it takes, so that it can be copied.
        let rows = layout.narrower(11).plain(&link, Style::new().cyan());
        for (i, row) in rows.into_iter().enumerate() {
            let label = if i == 0 { label } else { "" };
            let mut spans = vec![Span::from(format!(" {label:<9} ")).dim()];
            spans.extend(row.line.spans);
            lines.push(Line::from(spans));
        }
    }
    lines.push(Line::from("─".repeat(width)).dim());
    let text = finding.description().unwrap_or("No description.");
    lines.extend(layout.markdown(text).into_iter().map(|row| row.line));
    lines
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::portal::tests::{DETAIL, PAGE};

    fn text(line: &Line) -> String {
        line.spans.iter().map(|s| s.content.as_ref()).collect()
    }

    #[test]
    fn a_row_keeps_the_protocol_when_the_title_is_long() {
        let page: crate::portal::Page = serde_json::from_str(PAGE).unwrap();
        let finding = &page.items.unwrap()[0];
        let line = row(finding, 60, 8);
        assert_eq!(
            text(&line).trim_end(),
            format!(" high      Anyone can drain{}Pool", " ".repeat(24))
        );
        assert_eq!(line.spans[0].style.fg, Some(Color::Red));
        let narrow = text(&row(finding, 34, 8));
        assert!(
            narrow.contains("Anyone can…") && narrow.contains("Pool"),
            "{narrow}"
        );
        assert!(narrow.width() <= 34);
    }

    #[test]
    fn a_finding_has_its_markdown_laid_out() {
        let finding: Finding = serde_json::from_str(DETAIL).unwrap();
        let lines: Vec<String> = detail(&finding, 60).iter().map(text).collect();
        assert_eq!(lines[0], "Anyone can drain");
        assert!(lines[2].starts_with(" high "), "{lines:?}");
        // The stars that make text bold are not shown.
        assert!(
            lines.iter().any(|l| l.contains("No auth check.")),
            "{lines:?}"
        );
        assert!(lines.iter().all(|l| l.width() <= 60), "{lines:?}");

        // An address written as two links in a row is shown once, whole, and
        // a line number in it is not taken for a place in this contract.
        let address = "https://github.com/org/repo/blob/main/contracts-v2/pool/src/submit.rs#L89";
        let body = format!(
            "See [https://github.com/org/repo/blob/main/contracts]({address})[v2/pool/src/submit.rs#L89]({address}) and [the report](https://example.org/r)."
        );
        let split = DETAIL.replace("No **auth** check.", &body);
        let finding: Finding = serde_json::from_str(&split).unwrap();
        let rows = detail(&finding, 140);
        let lines: Vec<String> = rows.iter().map(text).collect();
        let at = lines.iter().position(|l| l.starts_with("See ")).unwrap();
        assert_eq!(
            lines[at],
            format!("See {address} and the report (https://example.org/r).")
        );
        let underlined = |s: &Span| {
            s.style
                .add_modifier
                .contains(ratatui::style::Modifier::UNDERLINED)
        };
        assert!(!rows[at].spans.iter().any(underlined));

        // Text that says more than the address is kept.
        let said = "[https://github.com/org/repo at commit 1a2b3c4](https://github.com/org/repo), \
                    [http_client.rs, line 40](https://example.org/r)";
        let finding: Finding =
            serde_json::from_str(&DETAIL.replace("No **auth** check.", said)).unwrap();
        let lines: Vec<String> = detail(&finding, 140).iter().map(text).collect();
        let shown = "https://github.com/org/repo at commit 1a2b3c4 (https://github.com/org/repo), \
                     http_client.rs, line 40 (https://example.org/r)";
        assert!(lines.iter().any(|l| l == shown), "{lines:?}");

        // A link longer than the window goes on below, whole.
        let link = format!(
            "https://example.org/{}/report.pdf#page=7",
            "audits/".repeat(20)
        );
        let long = DETAIL.replace("\"sourceUrl\":null", &format!("\"sourceUrl\":\"{link}\""));
        let finding: Finding = serde_json::from_str(&long).unwrap();
        let lines: Vec<String> = detail(&finding, 60).iter().map(text).collect();
        let from = lines.iter().position(|l| l.starts_with(" Source")).unwrap();
        let shown: String = (lines[from..].iter())
            .take_while(|l| !l.starts_with('─'))
            .map(|l| l[11..].trim_end())
            .collect();
        assert_eq!(shown, link);
        assert!(lines.iter().all(|l| l.width() <= 60), "{lines:?}");
    }
}
