//! Audit findings from the Stellar Security Portal, over its public REST API:
//! <https://stellarsecurityportal.com/api/swagger/public-v1/swagger.json>
//!
//! Only the words searched for are sent, never anything about the contract.

use crate::input::http_agent;
use serde::Deserialize;
use serde::de::DeserializeOwned;

pub const URL: &str = "https://stellarsecurityportal.com";

pub struct Portal {
    /// The portal's address, without a slash at the end.
    pub url: String,
    pub key: String,
}

#[derive(Debug, Deserialize)]
pub struct Page {
    #[serde(default)]
    pub items: Option<Vec<Finding>>,
    pub total: u32,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Finding {
    pub id: u32,
    title: Option<String>,
    severity: Option<String>,
    category: Option<String>,
    date: Option<String>,
    protocol: Option<Named>,
    auditor: Option<Named>,
    url: Option<String>,
    /// Markdown; only when the finding is asked for by its id.
    description: Option<String>,
    source_url: Option<String>,
}

#[derive(Debug, Deserialize)]
struct Named {
    name: Option<String>,
}

#[derive(Deserialize)]
struct ApiError {
    message: String,
}

impl Portal {
    /// The most relevant findings for some words, or the newest for none.
    pub fn search(&self, query: &str) -> Result<Page, String> {
        let mut parameters = vec![("pageSize", "50")];
        if !query.is_empty() {
            parameters.push(("query", query));
        }
        self.get("vulnerabilities", &parameters)
    }

    pub fn finding(&self, id: u32) -> Result<Finding, String> {
        self.get(&format!("vulnerabilities/{id}"), &[])
    }

    fn get<T: DeserializeOwned>(
        &self,
        path: &str,
        parameters: &[(&str, &str)],
    ) -> Result<T, String> {
        let mut response = http_agent()
            .get(format!("{}/api/public/v1/{path}", self.url))
            .query_pairs(parameters.iter().copied())
            .header("Authorization", format!("Bearer {}", self.key))
            // An error's body says what is wrong.
            .config()
            .http_status_as_error(false)
            .build()
            .call()
            .map_err(|e| format!("The Security Portal could not be reached: {e}"))?;
        let status = response.status();
        if status.is_success() {
            let body = response.body_mut().read_json();
            return body.map_err(|e| format!("The Security Portal sent an unexpected answer: {e}"));
        }
        let wait = response.headers().get("retry-after");
        let wait = wait.and_then(|v| v.to_str().ok()).map(String::from);
        let error: Option<ApiError> = response.body_mut().read_json().ok();
        let detail = error.map(|e| e.message).unwrap_or_default();
        Err(match (status.as_u16(), wait) {
            (401, _) => "The Security Portal did not accept your API key: \
                         save a new one with :portal key, or `soroban-ret portal-key`"
                .into(),
            (429, Some(seconds)) => {
                format!("The Security Portal's call limit is reached: try again in {seconds}s")
            }
            (code, _) => format!("The Security Portal answered {code}: {detail}"),
        })
    }
}

impl Finding {
    pub fn title(&self) -> &str {
        self.title.as_deref().unwrap_or("Untitled")
    }

    pub fn severity(&self) -> &str {
        self.severity.as_deref().unwrap_or("-")
    }

    /// Whose code it was found in, or else who found it.
    pub fn who(&self) -> String {
        let name = |n: &Option<Named>| n.as_ref().and_then(|n| n.name.clone());
        name(&self.protocol)
            .or(name(&self.auditor))
            .unwrap_or_else(|| "unknown protocol".into())
    }

    /// What is known besides the severity, in a few words each.
    pub fn facts(&self) -> Vec<String> {
        let name = |n: &Option<Named>| n.as_ref().and_then(|n| n.name.clone());
        let day = (self.date.as_deref()).map(|d| d.split('T').next().unwrap_or(d).to_string());
        let facts = [
            name(&self.protocol),
            name(&self.auditor).map(|a| format!("found by {a}")),
            self.category.clone(),
            day,
        ];
        let known = facts.into_iter().flatten();
        known.filter(|fact| !fact.is_empty()).collect()
    }

    /// Where it can be read in full.
    pub fn links(&self) -> Vec<(&'static str, String)> {
        let links = [("Portal", &self.url), ("Source", &self.source_url)];
        let known = links.into_iter();
        known
            .filter_map(|(label, link)| Some((label, link.clone().filter(|l| !l.is_empty())?)))
            .collect()
    }

    pub fn description(&self) -> Option<&str> {
        self.description.as_deref().filter(|d| !d.trim().is_empty())
    }

    /// One line for a list of findings.
    pub fn summary(&self) -> String {
        format!("{:<8} {} ({})", self.severity(), self.title(), self.who())
    }

    pub fn render(&self) -> String {
        let name = |n: &Option<Named>| n.as_ref().and_then(|n| n.name.clone());
        let day = self
            .date
            .as_deref()
            .map(|d| d.split('T').next().unwrap_or(d));
        let facts = [
            ("Severity", self.severity.clone()),
            ("Status", self.category.clone()),
            ("Protocol", name(&self.protocol)),
            ("Auditor", name(&self.auditor)),
            ("Date", day.map(String::from)),
            ("Portal", self.url.clone()),
            ("Source", self.source_url.clone()),
        ];
        let mut out = format!("{}\n\n", self.title.as_deref().unwrap_or("Untitled"));
        for (label, value) in facts {
            if let Some(value) = value.filter(|v| !v.is_empty()) {
                out += &format!("{label:<9} {value}\n");
            }
        }
        out + "\n" + self.description.as_deref().unwrap_or("No description.")
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::io::{Read, Write};

    /// A server that gives each answer in turn, and returns the requests.
    pub fn serve(
        answers: Vec<(&'static str, &'static str)>,
    ) -> (Portal, std::thread::JoinHandle<Vec<String>>) {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let portal = Portal {
            url: format!("http://{}", listener.local_addr().unwrap()),
            key: "secret".into(),
        };
        let requests = std::thread::spawn(move || {
            let answer = |(status, body): (&str, &str)| {
                let (mut stream, _) = listener.accept().unwrap();
                let mut request = Vec::new();
                while !request.ends_with(b"\r\n\r\n") {
                    let mut byte = [0];
                    stream.read_exact(&mut byte).unwrap();
                    request.push(byte[0]);
                }
                let length = body.len();
                write!(
                    stream,
                    "HTTP/1.1 {status}\r\nContent-Length: {length}\r\nConnection: close\r\n\r\n{body}"
                )
                .unwrap();
                String::from_utf8(request).unwrap()
            };
            answers.into_iter().map(answer).collect()
        });
        (portal, requests)
    }

    pub const PAGE: &str = r#"{"items":[{"id":7,"title":"Anyone can drain","severity":"high",
        "category":"Valid","tags":["auth"],"date":"2026-01-02T00:00:00Z",
        "protocol":{"id":1,"name":"Pool"},"auditor":null,"company":null,"report":null,
        "url":"https://x/7"}],"total":1,"page":1,"pageSize":50,"hasMore":false}"#;
    pub const DETAIL: &str = r#"{"id":7,"title":"Anyone can drain","severity":"high",
        "auditor":{"id":2,"name":"Firm"},"description":"No **auth** check.","sourceUrl":null}"#;

    #[test]
    fn findings_are_searched_and_opened() {
        let (portal, requests) = serve(vec![("200 OK", PAGE), ("200 OK", DETAIL)]);
        let page = portal.search("missing auth & more").unwrap();
        let found = &page.items.unwrap()[0];
        assert_eq!(found.summary(), "high     Anyone can drain (Pool)");
        let text = portal.finding(found.id).unwrap().render();
        assert!(text.contains("Auditor   Firm") && text.contains("No **auth** check."));

        let requests = requests.join().unwrap();
        let line = requests[0].lines().next().unwrap();
        assert!(
            line.contains("pageSize=50") && line.contains("query=missing"),
            "{line}"
        );
        assert!(!line.contains("& more"), "{line}");
        assert!(
            requests[0]
                .to_lowercase()
                .contains("authorization: bearer secret")
        );
        assert!(requests[1].starts_with("GET /api/public/v1/vulnerabilities/7 "));
    }

    #[test]
    fn errors_say_what_to_do() {
        let (portal, _requests) = serve(vec![
            (
                "401 Unauthorized",
                r#"{"error":"unauthorized","message":"no"}"#,
            ),
            ("429 Too Many Requests\r\nRetry-After: 30", ""),
            (
                "400 Bad Request",
                r#"{"error":"bad","message":"Query is too long"}"#,
            ),
        ]);
        let error = || portal.search("x").unwrap_err();
        assert!(error().contains("portal-key"));
        assert!(error().contains("try again in 30s"));
        assert!(error().contains("Query is too long"));
    }
}
