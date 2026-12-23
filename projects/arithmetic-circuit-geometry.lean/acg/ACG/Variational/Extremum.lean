import Mathlib.Data.Set.Finite.Lemmas

namespace ACG.Variational

/-- A finite search certifies a global minimum if every legal protocol
has a candidate of no greater cost. No metric or coordinates are involved. -/
theorem exists_optimal_of_finite_cover {P C : Type*} [LinearOrder C]
    (cost : P → C) {legal candidates : Set P} (finite : candidates.Finite)
    (nonempty : candidates.Nonempty) (valid : candidates ⊆ legal)
    (cover : ∀ p ∈ legal, ∃ q ∈ candidates, cost q ≤ cost p) :
    ∃ q ∈ candidates, q ∈ legal ∧ ∀ p ∈ legal, cost q ≤ cost p := by
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image candidates cost finite nonempty
  refine ⟨q, hq, valid hq, ?_⟩
  intro p hp
  obtain ⟨r, hr, hle⟩ := cover p hp
  exact (hmin r hr).trans hle

end ACG.Variational
