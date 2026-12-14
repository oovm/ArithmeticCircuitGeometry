import Mathlib.Analysis.Subadditive
import ACG.Foundation.LogMeasure
import ACG.Foundation.Order

open Filter Topology Set

noncomputable section

namespace ACG

/-- `batch.overhead`（蓝图 §3，ACGN 第 0 讲）— Fekete 摊销极限。

设批量尺度 `C n ≥ 1`，拼接因子 `c ≥ 1` 固定且 `C (m + n) ≤ c * C m * C n`。
则摊销对数代价 `log2 (C n) / n` 收敛，极限等于保留拼接开销的下确界
`inf_{n ≥ 1} log2 (c * C n) / n`。只在极限中消去固定开销，下确界中保留它。 -/
theorem tendsto_log2_batch (C : ℕ → ℝ) (hC : ∀ n, 1 ≤ C n) (c : ℝ) (hc : 1 ≤ c)
    (hsub : ∀ m n, C (m + n) ≤ c * C m * C n) :
    Tendsto (fun n : ℕ => log2 (C n) / (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ => log2 (c * C n) / (n : ℝ)) '' Ici 1))) := by
  set a : ℕ → ℝ := fun n => log2 (c * C n) with ha_def
  have hc0 : c ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hc)
  have hC0 : ∀ n, C n ≠ 0 := fun n => ne_of_gt (lt_of_lt_of_le zero_lt_one (hC n))
  have hpos : ∀ n, 0 < c * C n := fun n =>
    mul_pos (lt_of_lt_of_le zero_lt_one hc) (lt_of_lt_of_le zero_lt_one (hC n))
  have ha_mul : ∀ n, a n = log2 c + log2 (C n) := by
    intro n
    show log2 (c * C n) = _
    rw [log2_mul hc0 (hC0 n)]
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n =>
    (log2_nonneg (hpos n)).mpr (one_le_mul' hc (hC n))
  have hsub' : ∀ m n, c * C (m + n) ≤ (c * C m) * (c * C n) := by
    intro m n
    calc c * C (m + n) ≤ c * (c * C m * C n) :=
          mul_le_mul_of_nonneg_left (hsub m n) (by linarith)
      _ = (c * C m) * (c * C n) := by ring
  have ha_sub : Subadditive a := fun m n =>
    (log2_le_log2 (hpos (m + n)) (hsub' m n)).trans
      (Real.logb_mul (hpos m).ne' (hpos n).ne' |>.le)
  have hbdd : BddBelow (Set.range fun n : ℕ => a n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (ha_nonneg n) (Nat.cast_nonneg n)
  have hfa : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 (Subadditive.lim ha_sub)) :=
    ha_sub.tendsto_lim hbdd
  have hconv : Tendsto (fun n : ℕ => log2 c / (n : ℝ)) atTop (𝓝 0) :=
    Filter.Tendsto.div_atTop
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (log2 c : ℝ)) atTop (𝓝 (log2 c)))
      tendsto_natCast_atTop_atTop
  have hpoint : ∀ n : ℕ, log2 (C n) / (n : ℝ) = a n / (n : ℝ) - log2 c / (n : ℝ) := by
    intro n
    rw [ha_mul]
    ring
  have hmain : Tendsto (fun n : ℕ => log2 (C n) / (n : ℝ)) atTop
      (𝓝 (Subadditive.lim ha_sub)) := by
    have hsub_tendsto : Tendsto (fun n : ℕ => a n / (n : ℝ) - log2 c / (n : ℝ)) atTop
        (𝓝 (Subadditive.lim ha_sub)) := by
      convert hfa.sub hconv using 1
      · simp
    exact hsub_tendsto.congr' (Eventually.of_forall fun n => (hpoint n).symm)
  convert hmain using 1
  · unfold Subadditive.lim
    rfl

end ACG
