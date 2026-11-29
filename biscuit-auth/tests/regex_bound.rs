// SPDX-License-Identifier: Apache-2.0
use biscuit_auth::{
    builder::{AuthorizerBuilder, Binary, Check, CheckKind, Expression, Op, Predicate, Rule, Term},
    builder_ext::AuthorizerExt,
    error::{RunLimit, Token},
    AuthorizerLimits,
};
use std::time::Duration;

fn evaluate(pattern: &str) -> Result<biscuit_auth::datalog::Term, biscuit_auth::error::Expression> {
    use biscuit_auth::datalog::{Binary, Expression, Op, SymbolTable, TemporarySymbolTable};
    let mut symbols = SymbolTable::new();
    let input = symbols.add("b");
    let pattern = symbols.add(pattern);
    Expression {
        ops: vec![Op::Value(input), Op::Value(pattern), Op::Binary(Binary::Regex)],
    }
    .evaluate(&Default::default(), &mut TemporarySymbolTable::new(&symbols), &Default::default())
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
    AuthorizerBuilder::new()
        .check(check(pattern, input, tail))
        .unwrap()
        .allow_all()
        .set_limits(AuthorizerLimits {
            max_steps: 10_000,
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
        assert_eq!(result, Err(Token::RunLimit(RunLimit::TooManySteps)), "{name}");
    }
}
