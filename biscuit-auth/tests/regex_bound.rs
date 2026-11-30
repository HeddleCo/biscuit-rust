// SPDX-License-Identifier: Apache-2.0
use biscuit_auth::{
    AuthorizerLimits,
    builder::{AuthorizerBuilder, Binary, Check, CheckKind, Expression, Op, Predicate, Rule, Term},
    builder_ext::AuthorizerExt,
    error::{RunLimit, Token},
};
use std::time::Duration;

fn evaluate_input(
    pattern: &str,
    input: &str,
) -> Result<biscuit_auth::datalog::Term, biscuit_auth::error::Expression> {
    use biscuit_auth::datalog::{Binary, Expression, Op, SymbolTable, TemporarySymbolTable};
    let mut symbols = SymbolTable::new();
    let input = symbols.add(input);
    let pattern = symbols.add(pattern);
    Expression {
        ops: vec![
            Op::Value(input),
            Op::Value(pattern),
            Op::Binary(Binary::Regex),
        ],
    }
    .evaluate(
        &Default::default(),
        &mut TemporarySymbolTable::new(&symbols),
        &Default::default(),
    )
}

fn evaluate(pattern: &str) -> Result<biscuit_auth::datalog::Term, biscuit_auth::error::Expression> {
    evaluate_input(pattern, "b")
}

#[test]
fn regex_translation_red_global_fold() {
    let started = std::time::Instant::now();
    let result = evaluate(&format!("(?i){}", r"\p{Any}".repeat(842)));
    eprintln!("global fold RED: {result:?} in {:?}", started.elapsed());
    assert_eq!(result, Err(biscuit_auth::error::Expression::TooManySteps));
}

#[test]
fn regex_translation_red_scoped_fold() {
    let started = std::time::Instant::now();
    let result = evaluate(&r"(?i:\p{Any})".repeat(491));
    eprintln!("scoped fold RED: {result:?} in {:?}", started.elapsed());
    assert_eq!(result, Err(biscuit_auth::error::Expression::TooManySteps));
}

fn check(pattern: &str, input: &str, tail: &[Op]) -> Check {
    let mut ops = vec![
        Op::Value(Term::Str(input.into())),
        Op::Value(Term::Str(pattern.into())),
        Op::Binary(Binary::Regex),
    ];
    ops.extend_from_slice(tail);
    Check {
        queries: vec![Rule::new(
            Predicate::new("query".into(), vec![]),
            vec![],
            vec![Expression { ops }],
            vec![],
        )],
        kind: CheckKind::One,
    }
}

fn authorize(pattern: &str, input: &str, tail: &[Op]) -> Result<usize, Token> {
    authorize_with_steps(pattern, input, tail, 10_000)
}

fn authorize_with_steps(
    pattern: &str,
    input: &str,
    tail: &[Op],
    max_steps: u64,
) -> Result<usize, Token> {
    AuthorizerBuilder::new()
        .check(check(pattern, input, tail))
        .unwrap()
        .allow_all()
        .set_limits(AuthorizerLimits {
            max_steps,
            max_time: Duration::from_nanos(u64::MAX),
            ..Default::default()
        })
        .build_unauthenticated()
        .unwrap()
        .authorize()
}

#[test]
fn regex_translation_reds_are_refused_even_when_false_would_authorize() {
    for (name, pattern) in [
        ("global fold", format!("(?i){}", r"\p{Any}".repeat(842))),
        ("scoped fold", r"(?i:\p{Any})".repeat(491)),
    ] {
        let result = authorize(
            &pattern,
            "b",
            &[Op::Value(Term::Bool(false)), Op::Binary(Binary::Equal)],
        );
        assert_eq!(
            result,
            Err(Token::RunLimit(RunLimit::TooManySteps)),
            "{name}"
        );
    }
}

fn attacks() -> Vec<(String, String, bool)> {
    let mut shapes = vec![
        (
            "RED global".into(),
            format!("(?i){}", r"\p{Any}".repeat(842)),
            false,
        ),
        ("RED scoped".into(), r"(?i:\p{Any})".repeat(491), false),
        (
            "nested repetition".into(),
            "((a{0,1000}){0,1000}){0,1000}".into(),
            true,
        ),
        (
            "stacked ranges".into(),
            "[a-z]{1,1000}{1,1000}".into(),
            true,
        ),
        (
            "class alternation".into(),
            "(?:[a-z]|[A-Z]|[0-9])".repeat(280),
            true,
        ),
        ("mid-pattern fold".into(), "a(?i)b".into(), false),
        ("Greek script".into(), r"\p{Greek}".repeat(491), false),
        ("Han script".into(), r"\p{Script=Han}".repeat(400), false),
        ("negated class".into(), "[^a]".repeat(1000), false),
        ("POSIX complement".into(), "[[:^alpha:]]".repeat(490), false),
        ("dotall".into(), format!("(?s){}", ".".repeat(5800)), false),
        ("wildcard".into(), ".".repeat(5800), false),
        ("Unicode override".into(), r"(?u:\w)".repeat(800), false),
        ("hex Unicode".into(), r"\x{10FFFF}".into(), false),
        ("Unicode literal".into(), "é".into(), false),
        ("length limit".into(), "a".repeat(6001), false),
        (
            "CRED pattern upper bound".into(),
            "a".repeat(16 * 1024),
            false,
        ),
        ("near-budget literal".into(), "a".repeat(5890), true),
        ("near-budget classes".into(), "[a-z]".repeat(1178), true),
        ("near-budget ranges".into(), "a{1,9}".repeat(840), true),
        ("class set algebra".into(), "[a-z&&[a-m]]".repeat(450), true),
        ("huge repetition".into(), "a{4294967295}".into(), true),
        (
            "deep groups".into(),
            format!("{}a{}", "(".repeat(249), ")".repeat(249)),
            true,
        ),
    ];
    for class in [r"\w", r"\W", r"\d", r"\D", r"\s", r"\S", r"\b", r"\B"] {
        for fold in ["", "(?i)"] {
            let pattern = format!("{fold}{}", class.repeat(2800));
            shapes.push((format!("{class} {fold}"), pattern, false));
        }
    }
    shapes
}

#[test]
fn regex_dialect_self_attacks() {
    for (name, pattern, admitted) in attacks() {
        let result = evaluate(&pattern);
        assert_eq!(result.is_ok(), admitted, "{name}: {result:?}");
    }
    // A swallowed expression error must still refuse the whole authorizer.
    let mut refused = check(r"\w", "b", &[])
        .queries
        .remove(0)
        .expressions
        .remove(0)
        .ops;
    let ops = vec![
        Op::Value(Term::Bool(true)),
        Op::Closure(vec![], std::mem::take(&mut refused)),
        Op::Binary(Binary::TryOr),
    ];
    let check = Check {
        queries: vec![Rule::new(
            Predicate::new("query".into(), vec![]),
            vec![],
            vec![Expression { ops }],
            vec![],
        )],
        kind: CheckKind::One,
    };
    let mut reject = self::check(r"\w", "b", &[]);
    reject.kind = CheckKind::Reject;
    for check in [check, reject] {
        let result = AuthorizerBuilder::new()
            .check(check)
            .unwrap()
            .allow_all()
            .set_limits(AuthorizerLimits {
                max_steps: 10_000,
                max_time: Duration::from_nanos(u64::MAX),
                ..Default::default()
            })
            .build_unauthenticated()
            .unwrap()
            .authorize();
        assert_eq!(result, Err(Token::RunLimit(RunLimit::TooManySteps)));
    }
}

#[test]
fn regex_ascii_match_results() {
    use biscuit_auth::datalog::Term as ResultTerm;
    for (pattern, input, matched) in [
        ("^a[a-z]+$", "abc", true),
        ("^a[a-z]+$", "aé", false),
        ("[[:alpha:]]+", "é", false),
        ("[[:alpha:]]+", "abc", true),
        (r"\A(?:ab|cd){1,3}\z", "abcd", true),
        (r"\A(?:ab|cd){1,3}\z", "abcdx", false),
        (r"a\.b\n", "a.b\n", true),
        ("(?:a{0,1000}){0,100}a", "aaa", false),
    ] {
        assert_eq!(
            evaluate_input(pattern, input),
            Ok(ResultTerm::Bool(matched)),
            "{pattern} / {input}"
        );
        eprintln!("MATCH {pattern:?} / {input:?} = {matched}");
    }
}

#[test]
#[ignore = "release measurement, run explicitly on rackdog"]
fn regex_bound_measure() {
    for (name, pattern, admitted) in attacks() {
        let mut times = Vec::new();
        let mut result = None;
        for _ in 0..20 {
            let started = std::time::Instant::now();
            result = Some(evaluate(std::hint::black_box(&pattern)));
            times.push(started.elapsed());
        }
        times.sort();
        eprintln!(
            "MEASURE {name:?}: bytes={} admitted={admitted} result={result:?} median_us={:.3} max_us={:.3}",
            pattern.len(),
            (times[9].as_secs_f64() + times[10].as_secs_f64()) * 0.5e6,
            times[19].as_secs_f64() * 1e6
        );
    }
    for (name, body) in [
        ("empty groups", "^a?".to_string()),
        ("optional classes", "(?:[ac]|[bd])?".repeat(300)),
        ("optional alternations", "(?:ab|cd)?".repeat(100)),
        ("counted class", "[a-z]{0,300}".to_string()),
    ] {
        let pattern = format!("{}{}", body, "(?:)".repeat((5850 - body.len()) / 4));
        let (mut short, mut enough) = (0, 10_000);
        while enough - short > 1 {
            let mid = (short + enough) / 2;
            if authorize_with_steps(&pattern, "b", &[], mid).is_ok() {
                enough = mid;
            } else {
                short = mid;
            }
        }
        let mut times = Vec::new();
        for _ in 0..20 {
            let started = std::time::Instant::now();
            let result = authorize(&pattern, "b", &[]);
            times.push(started.elapsed());
            assert!(result.is_ok(), "{}: {:?}", name, result);
        }
        times.sort();
        eprintln!(
            "ADMITTED AUTHORIZER {name}: bytes={} steps={enough} median_us={:.3} max_us={:.3}",
            pattern.len(),
            (times[9].as_secs_f64() + times[10].as_secs_f64()) * 0.5e6,
            times[19].as_secs_f64() * 1e6
        );
    }
}
