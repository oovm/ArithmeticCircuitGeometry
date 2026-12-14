//! Verify the figure inputs and render the evidence selected by the catalog.
use crate::replay;
use acg_core::case::{Case, Scope};
use acg_core::equality::truth_value;
use acg_presentation::{EqualityRow, equality_plate};
use serde_json::{Value, json};

pub fn render(id: &str, cases: &[Case]) -> Result<Value, String> {
    if id != "eq2-collision" {
        return Err(format!("unknown figure {id}"));
    }
    let [all, one] = cases else {
        return Err(format!("{id}: expected the full and first-bit cases, in that order"));
    };
    if all.task.width != 2
        || one.task.width != 2
        || all.protocol.encode != "identity"
        || one.protocol.encode != "first-bit"
        || all.id == one.id
    {
        return Err(format!("{id}: expected distinct two-bit cases with identity and first-bit encoding"));
    }
    let full = replay(all)?;
    let short = replay(one)?;
    let collision = match (full.scope, short.scope, short.first_failure.as_ref()) {
        (Scope::CheckedFinite, Scope::Counterexample, Some(collision)) if collision.bob == 0 => collision,
        _ => return Err(format!("{id}: equality evidence does not support the selected Bob input")),
    };
    let full_table = all.encoding_table();
    let short_table = one.encoding_table();
    let row =
        |table: &[usize], alice| EqualityRow { alice, message: table[alice], expected: truth_value(alice, collision.bob) };
    let left = std::array::from_fn(|alice| row(&full_table, alice));
    let right = std::array::from_fn(|alice| row(&short_table, alice));
    let svg = equality_plate(&left, &right).map_err(|e| format!("{id}: {e}"))?;
    Ok(json!({
        "svg": svg,
        "summary": {
            "schema": "acg.figure/v1",
            "id": id,
            "claim": all.claim,
            "sources": [full, short],
            "cost_unit": "bits",
            "bob": collision.bob,
            "drawn_rows": left.len() + right.len(),
            "truncated": false,
            "alt": "固定 Bob 为 00。完整发送区分四种输入；仅发首位时，00 与 01 同发 0，却要求相反的答案。"
        }
    }))
}
