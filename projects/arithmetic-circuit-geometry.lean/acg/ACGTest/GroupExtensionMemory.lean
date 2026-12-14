import ACG.Applications.GroupExtensionMemory
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

namespace ACGTest.GroupExtensionMemory

open ACG.Applications

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev C₄ := Multiplicative (ZMod 4)

private instance : Finite (C₂ ⋊[(1 : C₂ →* MulAut C₂)] C₂) :=
  Finite.of_injective (fun x => (x.left, x.right)) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases h
    rfl)

/-- The trivial action gives the direct product and its projection. -/
theorem directProduct_cost :
    minimumExtensionMemory (SemidirectProduct.toGroupExtension (1 : C₂ →* MulAut C₂)) = 1 :=
  minimumExtensionMemory_eq_one_iff.mpr ⟨SemidirectProduct.inr_splitting _⟩

private def reduce : C₄ →* C₂ :=
  (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom.toMultiplicative

private theorem reduce_surjective : Function.Surjective reduce :=
  ZMod.castHom_surjective (show 2 ∣ 4 by decide)

private def cyclicExtension : GroupExtension reduce.ker C₄ C₂ where
  inl := reduce.ker.subtype
  rightHom := reduce
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := reduce.ker.range_subtype
  rightHom_surjective := reduce_surjective

private theorem reduce_ker_card : Nat.card reduce.ker = 2 := by
  have h := Subgroup.card_ker_mul_card_of_surjective reduce_surjective
  change Nat.card reduce.ker * Nat.card (ZMod 2) = Nat.card (ZMod 4) at h
  simp only [Nat.card_eq_fintype_card, ZMod.card] at h ⊢
  omega

private theorem cyclic_not_split : ¬ Nonempty cyclicExtension.Splitting := by
  rintro ⟨s⟩
  let g : C₂ := Multiplicative.ofAdd (1 : ZMod 2)
  have hg : g * g = 1 := by decide
  have hproj : reduce (s g) = g := s.toSection.rightInverse_rightHom g
  have hsq : s g * s g = 1 := by rw [← map_mul, hg, map_one]
  have hcheck : ∀ x : ZMod 4,
      x + x = 0 → ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) x ≠ 1 := by decide
  exact hcheck (Multiplicative.toAdd (s g)) hsq hproj

/-- Reduction modulo two from the cyclic group of order four costs two states. -/
theorem cyclic_cost : minimumExtensionMemory cyclicExtension = 2 := by
  have hone := mt (minimumExtensionMemory_eq_one_iff (S := cyclicExtension)).mp cyclic_not_split
  obtain ⟨s, _, hs⟩ := exists_section_minimumExtensionMemory (S := cyclicExtension)
  have hpos : 0 < minimumExtensionMemory cyclicExtension := hs ▸ Nat.card_pos
  have hle : extensionMemory s ≤ reduce.ker := inf_le_right
  have hcard := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
    (Subgroup.inclusion_injective hle)
  rw [hs, reduce_ker_card] at hcard
  omega

end ACGTest.GroupExtensionMemory
