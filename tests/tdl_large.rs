use std::time::{Duration, Instant};

use sungma_lang::tdl;

const LARGE: usize = 2 * 1024 * 1024;

const LINEAR_TIME_BOUND: Duration = Duration::from_secs(60);

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

#[test]
fn the_printer_has_no_size_limit() -> TestResult {
    const RELATION_LINE_BYTES: usize = 22;
    let relations: String = (0..=LARGE / RELATION_LINE_BYTES)
        .map(|i| format!("  r{i:07}<@identity>\n"))
        .collect();
    let text = format!("namespace: t\n{relations}");
    assert!(text.len() > LARGE);
    let document = tdl::parse_one(&text)?;
    let printed = tdl::print(&[(&document.namespace, &document.relations)]);
    assert_eq!(printed, text);
    Ok(())
}

#[test]
fn many_lists_left_open_are_read_in_linear_time() {
    let text = format!(
        "namespace: t\n{}{}",
        "  a<b\n".repeat(150_000),
        "  c: d\n".repeat(150_000)
    );
    let start = Instant::now();
    assert!(tdl::parse(&text).is_err());
    assert!(start.elapsed() < LINEAR_TIME_BOUND);
}
