import Mathlib.Topology.Instances.Real.Lemmas
import ACG.Algebra.Spectrum

open Filter Topology

namespace ACG

open ResourceTheory

/-- 白盒夹逼（`algebra.collapse`，蓝图 §3）：若 `U^{∥ l n} ⊑ X^{∥ n} ⊑ U^{∥ u n}`，
且 `l n / n`、`u n / n` 同趋于 `r`，则每个熵函数在 `X` 上都取 `r`。
单端口或本地自由计算不自动提供双向夹逼，此处假设两侧夹逼成立。 -/
theorem entropy_eq_of_squeeze [ResourceTheory R] (S : EntropyFunction R) (X : R) (l u : ℕ → ℕ) (r : ℝ)
    (hl : ∀ n, (U : R) ^ (l n) ≤ X ^ n)
    (hu : ∀ n, X ^ n ≤ (U : R) ^ (u n))
    (hlr : Tendsto (fun n : ℕ => (l n : ℝ) / n) atTop (𝓝 r))
    (hur : Tendsto (fun n : ℕ => (u n : ℝ) / n) atTop (𝓝 r)) :
    S X = r := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      (l n : ℝ) / n ≤ S X ∧ S X ≤ (u n : ℝ) / n :=
    (eventually_ge_atTop 1).mono fun n hn =>
      S.bounds_of_squeeze (by omega) (hl n) (hu n)
  have hsqueeze : Tendsto (fun n : ℕ => (S X : ℝ)) atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlr hur
      (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
  exact tendsto_nhds_unique tendsto_const_nhds hsqueeze

/-- 夹逼坍缩到单点（`algebra.collapse`）：双向夹逼同极限且存在熵函数时，谱为单点集。
非空性必须单独假设——只有夹逼不能排除空谱。 -/
theorem spectrum_singleton_of_squeeze [ResourceTheory R] (X : R) (l u : ℕ → ℕ) (r : ℝ)
    (hl : ∀ n, (U : R) ^ (l n) ≤ X ^ n)
    (hu : ∀ n, X ^ n ≤ (U : R) ^ (u n))
    (hlr : Tendsto (fun n : ℕ => (l n : ℝ) / n) atTop (𝓝 r))
    (hur : Tendsto (fun n : ℕ => (u n : ℝ) / n) atTop (𝓝 r))
    (hS : Nonempty (EntropyFunction R)) :
    Spectrum R X = {r} := by
  obtain ⟨S⟩ := hS
  have hX : S X = r := entropy_eq_of_squeeze S X l u r hl hu hlr hur
  ext s
  rw [Spectrum, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S', rfl⟩
    exact entropy_eq_of_squeeze S' X l u r hl hu hlr hur
  · intro hs
    exact ⟨S, by rw [hs]; exact hX⟩

end ACG
