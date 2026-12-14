import ACG.Applications.GroupExtensionMemory
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace ACGTest.GroupExtensionMemory

open ACG.Applications

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev C₄ := Multiplicative (ZMod 4)

private instance {N G : Type} [Group N] [Group G] [Finite N] [Finite G]
    (φ : G →* MulAut N) : Finite (N ⋊[φ] G) :=
  Finite.of_injective SemidirectProduct.equivProd SemidirectProduct.equivProd.injective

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

section PrimePower

variable {p a b : ℕ}

private abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)

private theorem pow_dvd_pow_add (p a b : ℕ) : p ^ a ∣ p ^ (a + b) :=
  ⟨p ^ b, pow_add p a b⟩

private def primePowerReduce (p a b : ℕ) : Cyclic (p ^ (a + b)) →* Cyclic (p ^ a) :=
  (ZMod.castHom (pow_dvd_pow_add p a b) (ZMod (p ^ a))).toAddMonoidHom.toMultiplicative

private def primePowerExtension (p a b : ℕ) :
    GroupExtension (primePowerReduce p a b).ker (Cyclic (p ^ (a + b))) (Cyclic (p ^ a)) where
  inl := (primePowerReduce p a b).ker.subtype
  rightHom := primePowerReduce p a b
  inl_injective := Subtype.val_injective
  range_inl_eq_ker_rightHom := (primePowerReduce p a b).ker.range_subtype
  rightHom_surjective := ZMod.castHom_surjective (pow_dvd_pow_add p a b)

private theorem closure_section_primePower (hp : p.Prime) (ha : 0 < a)
    (s : (primePowerExtension p a b).Section) : Subgroup.closure (Set.range s) = ⊤ := by
  let : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let x := s (Multiplicative.ofAdd (1 : ZMod (p ^ a)))
  let z := Multiplicative.toAdd x
  have hx : x ∈ Subgroup.closure (Set.range s) := Subgroup.subset_closure ⟨_, rfl⟩
  have hproj : ZMod.castHom (pow_dvd_pow_add p a b) (ZMod (p ^ a)) z = 1 :=
    s.rightInverse_rightHom _
  have hunit : IsUnit ((z.val : ℕ) : ZMod (p ^ a)) := by
    rw [← map_natCast (ZMod.castHom (pow_dvd_pow_add p a b) (ZMod (p ^ a))),
      ZMod.natCast_zmod_val, hproj]
    exact isUnit_one
  have hz : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega)).mpr
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).mp hunit)
  obtain ⟨u, hu⟩ := hz
  apply top_unique
  intro y _
  let n := (Multiplicative.toAdd y * (↑u⁻¹ : ZMod (p ^ (a + b)))).val
  have hy : x ^ n = y := by
    apply Multiplicative.toAdd.injective
    change n • z = Multiplicative.toAdd y
    rw [nsmul_eq_mul, show (n : ZMod (p ^ (a + b))) = _ from ZMod.natCast_zmod_val _, ← hu,
      mul_assoc, Units.inv_mul, mul_one]
  exact hy ▸ (Subgroup.closure (Set.range s)).pow_mem hx n

private theorem primePower_ker_card (hp : p.Prime) :
    Nat.card (primePowerReduce p a b).ker = p ^ b := by
  let : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := Subgroup.card_ker_mul_card_of_surjective (primePowerExtension p a b).rightHom_surjective
  change Nat.card (primePowerReduce p a b).ker * Nat.card (ZMod (p ^ a)) =
    Nat.card (ZMod (p ^ (a + b))) at h
  have hcard (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard, hcard] at h
  exact mul_right_cancel₀ (pow_ne_zero a hp.ne_zero)
    (h.trans ((pow_add p a b).trans (mul_comm _ _)))

/-- A positive prime-power quotient forces all kernel elements to be stored. -/
theorem primePower_cost (hp : p.Prime) (ha : 0 < a) :
    letI : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    minimumExtensionMemory (primePowerExtension p a b) = p ^ b := by
  let : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨s, _, hs⟩ := exists_section_minimumExtensionMemory (S := primePowerExtension p a b)
  rw [← hs, extensionMemory, closure_section_primePower hp ha s, top_inf_eq]
  exact primePower_ker_card hp

/-- The cyclic reduction has the very same cyclic kernel as the product projection. -/
noncomputable def primePowerKernelEquiv (hp : p.Prime) :
    Cyclic (p ^ b) ≃* (primePowerReduce p a b).ker := by
  have ambient : IsCyclic (Cyclic (p ^ (a + b))) :=
    isAddCyclic_additive_iff.mp (by change IsAddCyclic (ZMod (p ^ (a + b))); infer_instance)
  letI := ambient
  rw [← primePower_ker_card (a := a) (b := b) hp]
  exact zmodCyclicMulEquiv inferInstance

/-- The split projection with the same kernel and quotient always costs one state. -/
theorem primePower_directProduct_cost (hp : p.Prime) :
    letI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
    letI : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
    minimumExtensionMemory
      (SemidirectProduct.toGroupExtension (1 : Cyclic (p ^ a) →* MulAut (Cyclic (p ^ b)))) = 1 := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact minimumExtensionMemory_eq_one_iff.mpr ⟨SemidirectProduct.inr_splitting _⟩

end PrimePower

end ACGTest.GroupExtensionMemory
