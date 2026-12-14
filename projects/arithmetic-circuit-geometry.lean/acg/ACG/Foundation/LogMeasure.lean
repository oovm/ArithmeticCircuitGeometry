import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

namespace ACG

/-- 以二为底的对数。代价单位取比特，见蓝图 §3 的单位约定。 -/
def log2 (x : ℝ) : ℝ := Real.logb 2 x

theorem log2_one : log2 1 = 0 := Real.logb_one

theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y :=
  Real.logb_mul hx hy

/-- 正尺度上的单调性：`0 < x ≤ y` 时 `log2 x ≤ log2 y`。 -/
theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) hx hxy

/-- 非负性判据：正尺度上 `0 ≤ log2 x` 当且仅当 `1 ≤ x`。零门、空资源不取对数。 -/
theorem log2_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ log2 x ↔ 1 ≤ x := by
  rw [log2, Real.le_logb_iff_rpow_le (show (1 : ℝ) < 2 by norm_num) hx]
  norm_num

/-- 正尺度上的严格单调：`0 < x < y` 时 `log2 x < log2 y`。 -/
theorem log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  Real.logb_lt_logb (show (1 : ℝ) < 2 by norm_num) hx hxy

end ACG
