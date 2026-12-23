import ACG.Geometry.MetricRouting
import ACG.Algebra.Spectrum

/-! A necessary condition for isometric embedding in a CAT(0) space.
Only the squared midpoint inequality is used; no completion theorem is assumed. -/

namespace ACG.Geometry

variable {α : Type*}

/-- An extra hypothesis on an ambient space, not on ports or protocols. -/
def SquaredMidpoints (d : PseudoMetric α) : Prop :=
  ∀ a c, ∃ m, ∀ z, 2 * d.dist z m ^ 2 + d.dist a c ^ 2 / 2 ≤
    d.dist z a ^ 2 + d.dist z c ^ 2

theorem quadrilateral_of_squared_midpoints {d : PseudoMetric α}
    (h : SquaredMidpoints d) (a b c e : α) :
    d.dist a c ^ 2 + d.dist b e ^ 2 ≤
      d.dist a b ^ 2 + d.dist b c ^ 2 + d.dist c e ^ 2 + d.dist e a ^ 2 := by
  obtain ⟨m, hm⟩ := h a c
  have ht := d.triangle b m e
  rw [d.symm m e] at ht
  have hs := pow_le_pow_left₀ (d.nonneg b e) ht 2
  have hb := hm b
  have he := hm e
  rw [d.symm b a] at hb
  rw [d.symm e c] at he
  linarith [sq_nonneg (d.dist b m - d.dist e m)]

namespace FourPorts

/-- A port is identified by the two sides of two cuts on which it lies. -/
abbrev Port := Bool × Bool

def crossing (a b : Bool) : ℕ := if a = b then 0 else 1

def link (p q : Port) : TwoAxis := ⟨crossing p.1 q.1, crossing p.2 q.2⟩

/-- A normalized additive monotone of the two independent counts. -/
noncomputable def mean : EntropyFunction TwoAxis :=
  TwoAxis.weightedEntropyFunction (1 / 2) ⟨by norm_num, by norm_num⟩

private theorem length_eq (p q : Port) :
    mean (link p q) = ((crossing p.1 q.1 : ℝ) + crossing p.2 q.2) / 2 := by
  simp [mean, TwoAxis.weightedEntropyFunction, link]
  ring

private theorem cross_triangle (x y z : Bool) :
    (crossing x z : ℝ) ≤ crossing x y + (crossing y z : ℝ) := by
  cases x <;> cases y <;> cases z <;> norm_num [crossing]

noncomputable def distance : PseudoMetric Port where
  dist p q := mean (link p q)
  nonneg p q := by
    rw [length_eq]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  self p := by simp [length_eq, crossing]
  symm p q := by simp [length_eq, crossing, eq_comm]
  triangle p q r := by
    simp only [length_eq]
    linarith [cross_triangle p.1 q.1 r.1, cross_triangle p.2 q.2 r.2]

/-- The four sides have length 1/2 and the diagonals length 1. Even adding
new intermediate sites cannot realize these lengths in a space with CN. -/
theorem no_midpoint_embedding {d : PseudoMetric α} (h : SquaredMidpoints d)
    (f : Port → α) (preserve : ∀ p q, d.dist (f p) (f q) = distance.dist p q) : False := by
  have bad := quadrilateral_of_squared_midpoints h (f (false, false)) (f (true, false))
    (f (true, true)) (f (false, true))
  simp only [preserve] at bad
  norm_num [distance, length_eq, crossing] at bad

end FourPorts
end ACG.Geometry
