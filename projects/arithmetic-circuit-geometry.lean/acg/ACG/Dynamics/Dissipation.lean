import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ACG.Algebra.PreorderedMonoid

namespace ACG
namespace Dynamics

open scoped BigOperators

/-- 合法链（蓝图 §5）：同一资源理论上逐步可模拟的序列，`X (i+1) ⊑ X i`。 -/
structure Chain (R : Type u) [ResourceTheory R] where
  X : ℕ → R
  step : ∀ i, X (i + 1) ≤ X i

/-- 单步耗散：同一熵函数、同一链上 `D i = S (X i) - S (X (i+1))`。 -/
def dissipation [ResourceTheory R] (S : EntropyFunction R) (c : Chain R) (i : ℕ) : ℝ :=
  S (c.X i) - S (c.X (i + 1))

/-- 每步耗散非负（`dynamics.chain`）：单调性把合法模拟变成读数下降。 -/
theorem dissipation_nonneg [ResourceTheory R] (S : EntropyFunction R) (c : Chain R) (i : ℕ) :
    0 ≤ dissipation S c i := by
  show 0 ≤ S (c.X i) - S (c.X (i + 1))
  exact sub_nonneg.mpr (S.monotone' (c.step i))

/-- 望远镜恒等式（`dynamics.chain`，蓝图 §5）：可用量加累计耗散等于初值。
零步时和为空，恒等式退化为 `S (X 0) = S (X 0)`。 -/
theorem dissipation_identity [ResourceTheory R] (S : EntropyFunction R) (c : Chain R) (N : ℕ) :
    S (c.X N) + ∑ i ∈ Finset.range N, dissipation S c i = S (c.X 0) := by
  induction N with
  | zero => simp [dissipation]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    simp only [dissipation] at ih ⊢
    linarith

/-- 排除准则（蓝图 §5）：同一候选同时满足初值上界 `B`、终值下界 `L`、
总耗散下界 `D`，而 `L + D > B` 时该候选被排除。不同局部投影的下降不能相加，
这里全部读数来自同一熵函数与同一条链。 -/
theorem candidate_excluded [ResourceTheory R] (S : EntropyFunction R) (c : Chain R) (N : ℕ)
    (B L D : ℝ) (hB : S (c.X 0) ≤ B) (hL : L ≤ S (c.X N))
    (hD : D ≤ ∑ i ∈ Finset.range N, dissipation S c i) (hgap : L + D > B) : False := by
  have h := dissipation_identity S c N
  simp only [dissipation] at h hD
  linarith

end Dynamics
end ACG
