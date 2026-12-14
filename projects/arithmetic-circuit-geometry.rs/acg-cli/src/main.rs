//! `acg` 命令行：读取 `acg.case/v1` 实例，输出 `acg.result/v1` 结果。
//!
//! 用法：
//! - `acg run <fixture.json>`：执行单个实例。
//! - `acg audit`：运行内置 M0 对照（恒等协议重放 + 一比特穷举扫描）。

use acg_core::case::{Case, Failure, Outcome, Scope};
use acg_core::equality::{adversarial_pair, domain_size, truth_value};
use acg_search::sweep;
use std::process::ExitCode;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.as_slice() {
        [cmd, path] if cmd == "run" => run_file(path),
        [cmd] if cmd == "audit" => audit(),
        _ => {
            eprintln!("usage: acg run <fixture.json> | acg audit");
            return ExitCode::FAILURE;
        }
    };
    match result {
        Ok(json) => {
            println!("{json}");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::FAILURE
        }
    }
}

fn run_file(path: &str) -> Result<String, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("读取 {path} 失败: {e}"))?;
    let case: Case = serde_json::from_str(&text).map_err(|e| format!("解析失败: {e}"))?;
    run_case(&case).map(|o| serde_json::to_string_pretty(&o).unwrap())
}

/// 执行一个已校验实例：精确重放或反例搜索。
pub fn run_case(case: &Case) -> Result<Outcome, String> {
    case.validate()?;
    let encode = case.encoding_table();
    let domain = domain_size(case.task.width);
    let messages = if case.protocol.encode == "identity" {
        domain
    } else {
        2
    };
    acg_core::equality::validate_encode(&encode, domain, messages)?;

    let mut outcome = Outcome::new(case, &encode);
    if let Some(pair) = adversarial_pair(&encode) {
        // 碰撞存在：任何解码器都会在候选对之一上出错，报首个失败输入。
        outcome.scope = Scope::Counterexample;
        outcome.worst_cost_bits = case.task.width.max(1);
        outcome.first_failure = Some(Failure {
            alice: pair.force_false.0,
            bob: pair.force_false.1,
            expected: truth_value(pair.force_false.0, pair.force_false.1),
            message: pair.message,
            note: format!(
                "输入 {} 与 {} 发出同一消息；取 Bob 输入 {} 时两运行要求相反答案",
                pair.keep_true.0, pair.force_false.0, pair.force_false.1
            ),
        });
        outcome.trace = vec![
            format!("collision keep_true={:?}", pair.keep_true),
            format!("collision force_false={:?}", pair.force_false),
            format!("message={}", pair.message),
        ];
    } else {
        // 单射编码：恒等解码 `equals` 重放全部输入对。
        let decode = |msg: usize, bob: usize| msg == bob;
        let mut failures = 0;
        for alice in 0..domain {
            for bob in 0..domain {
                let observed = acg_core::equality::replay(&encode, &decode, alice, bob);
                if observed != truth_value(alice, bob) {
                    failures += 1;
                }
            }
        }
        if failures != 0 {
            return Err(format!("协议重放失败 {failures} 次，与模型不符"));
        }
        outcome.scope = Scope::CheckedFinite;
        outcome.worst_cost_bits = case.task.width;
        outcome.trace = vec![
            format!("replayed {} input pairs", domain * domain),
            format!("worst fixed-length cost = {} bits", case.task.width),
        ];
    }
    Ok(outcome)
}

/// 内置 M0 审计：正例（发全部输入）与反例（只发首位）+ 16 表穷举对照。
fn audit() -> Result<String, String> {
    let identity: Case = serde_json::from_str(include_str!("../fixtures/eq-2-send-all.json"))
        .map_err(|e| e.to_string())?;
    let first_bit: Case = serde_json::from_str(include_str!("../fixtures/eq-2-first-bit.json"))
        .map_err(|e| e.to_string())?;
    let send_all = run_case(&identity)?;
    let one_bit = run_case(&first_bit)?;
    let report = sweep(2, 1);
    if !(report.tables == 16 && report.all_collide) {
        return Err("两位相等性 16 表穷举与鸽笼原理矛盾".to_string());
    }
    if send_all.scope != Scope::CheckedFinite || one_bit.scope != Scope::Counterexample {
        return Err("内置对照与预期范围不符".to_string());
    }
    let json = serde_json::json!({
        "schema": acg_core::case::RESULT_SCHEMA,
        "send_all": send_all,
        "one_bit": one_bit,
        "sweep": { "tables": report.tables, "all_collide": report.all_collide },
    });
    Ok(serde_json::to_string_pretty(&json).unwrap())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn send_all_fixture_is_checked_finite() {
        let case: Case =
            serde_json::from_str(include_str!("../fixtures/eq-2-send-all.json")).unwrap();
        let outcome = run_case(&case).unwrap();
        assert_eq!(outcome.scope, Scope::CheckedFinite);
        assert_eq!(outcome.worst_cost_bits, 2);
        assert!(outcome.first_failure.is_none());
    }

    #[test]
    fn first_bit_fixture_yields_counterexample() {
        let case: Case =
            serde_json::from_str(include_str!("../fixtures/eq-2-first-bit.json")).unwrap();
        let outcome = run_case(&case).unwrap();
        assert_eq!(outcome.scope, Scope::Counterexample);
        let failure = outcome.first_failure.unwrap();
        assert!(!failure.expected);
        assert_eq!((failure.alice, failure.bob), (1, 0));
    }

    #[test]
    fn audit_passes() {
        audit().unwrap();
    }
}
