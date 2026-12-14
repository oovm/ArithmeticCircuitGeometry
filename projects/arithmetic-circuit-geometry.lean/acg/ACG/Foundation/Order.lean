import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ACG

/-- 代价下界的两种等价写法：`b ≥ S X − S Y` 与 `S X ≤ S Y + b`。
基本命题以第一种形式陈述，证明内部按第二种形式使用。 -/
theorem cost_ge_iff (x y b : ℝ) : b ≥ x - y ↔ x ≤ y + b := by
  constructor <;> intro h <;> linarith

/-- 正尺度的乘积仍为正尺度：拼接因子与批量尺度都至少为 `1` 时，乘积至少为 `1`。
用于把 `c ≥ 1`、`C n ≥ 1` 合成 `c * C n ≥ 1`，保证对数非负。 -/
theorem one_le_mul' {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  calc 1 = 1 * 1 := by ring
    _ ≤ a * b := mul_le_mul ha hb (by linarith) (by linarith)

end ACG
