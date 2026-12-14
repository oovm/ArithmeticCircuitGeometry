import ACG.Protocol.PrefixRegister
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

namespace ACG.Applications

open Protocol

variable {N E G : Type} [Group N] [Group E] [Group G]
variable {S : GroupExtension N E G} (s : S.Section)

/-- The part of the generated subgroup invisible to the free register. -/
def extensionMemory : Subgroup E :=
  Subgroup.closure (Set.range s) ⊓ S.rightHom.ker

private theorem lift_mem (g : G) : s g ∈ Subgroup.closure (Set.range s) :=
  Subgroup.subset_closure ⟨g, rfl⟩

/-- Store the left correction to the chosen lift of the free prefix product. -/
def extensionProtocol : PrefixRegister G G E (extensionMemory s) where
  initial := 1
  step p k g := ⟨(k : E) * s p * s g * (s (p * g))⁻¹, by
    refine ⟨?_, ?_⟩
    · exact (Subgroup.closure (Set.range s)).mul_mem
        (mul_mem (mul_mem k.property.1 (lift_mem s p)) (lift_mem s g))
        ((Subgroup.closure (Set.range s)).inv_mem (lift_mem s (p * g)))
    · have hk : S.rightHom (k : E) = 1 := k.property.2
      have hs : ∀ x : G, S.rightHom (s x) = x := s.rightInverse_rightHom
      change S.rightHom _ = 1
      simp only [map_mul, map_inv, hk, hs, one_mul, mul_inv_cancel]⟩
  read p k := (k : E) * s p

/-- The correction protocol works after every prefix, including the empty word. -/
theorem extensionProtocol_correct (h₁ : s 1 = 1) :
    (extensionProtocol s).Correct List.prod (fun w => (w.map s).prod) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => simpa [extensionProtocol] using h₁
  | append_singleton w g ih =>
    change ((extensionProtocol s).state List.prod (w ++ [g]) : E) *
      s ((w ++ [g]).prod) = ((w ++ [g]).map s).prod
    rw [PrefixRegister.state_append_singleton]
    change (((extensionProtocol s).state List.prod w : E) * s w.prod * s g *
      (s (w.prod * g))⁻¹) * s ((w ++ [g]).prod) = ((w ++ [g]).map s).prod
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.map_append,
      List.map_cons, List.map_nil]
    rw [inv_mul_cancel_right]
    exact congrArg (· * s g) ih

/-- Every kernel correction is reached by a positive word with free product one.
Finiteness is used to pass from subgroup generation to monoid generation. -/
theorem extensionMemory_reachable [Finite E] (k : extensionMemory s) :
    ∃ w : List G, w.prod = 1 ∧ (w.map s).prod = (k : E) := by
  have hk : (k : E) ∈ (Subgroup.closure (Set.range s)).toSubmonoid := k.property.1
  rw [Subgroup.closure_toSubmonoid_of_finite] at hk
  obtain ⟨l, hl, hp⟩ := Submonoid.exists_list_of_mem_closure hk
  refine ⟨l.map S.rightHom, ?_, ?_⟩
  · rw [← S.rightHom.map_list_prod, hp]
    exact k.property.2
  · rw [List.map_map]
    have he : l.map (s ∘ S.rightHom) = l := by
      suffices l.map (s ∘ S.rightHom) = l.map id by simpa only [List.map_id] using this
      apply List.map_congr_left
      intro e he
      obtain ⟨g, rfl⟩ := hl e he
      exact congrArg s (s.rightInverse_rightHom g)
    rw [he, hp]

/-- The correction protocol's state count is a lower bound for every exact
protocol with the same prescribed register and fixed section. -/
theorem extensionMemory_card_le [Fintype (extensionMemory s)] [Finite E]
    {M : Type} [Fintype M] (p : PrefixRegister G G E M)
    (h : p.Correct List.prod (fun w => (w.map s).prod)) :
    Fintype.card (extensionMemory s) ≤ Fintype.card M := by
  classical
  choose w hw hout using extensionMemory_reachable s
  apply p.card_le_memory h 1 w hw
  intro i j hij
  exact Subtype.ext ((hout i).symm.trans (hij.trans (hout j)))

private theorem closure_section_map :
    (Subgroup.closure (Set.range s)).map S.rightHom = ⊤ := by
  apply top_unique
  intro g _
  exact Subgroup.mem_map.mpr ⟨s g, lift_mem s g, s.rightInverse_rightHom g⟩

private theorem exists_normalized_section_in (H : Subgroup E)
    (hH : H.map S.rightHom = ⊤) :
    ∃ t : S.Section, t 1 = 1 ∧ ∀ g, t g ∈ H := by
  classical
  have hsurj (g : G) : ∃ e ∈ H, S.rightHom e = g :=
    Subgroup.mem_map.mp (hH ▸ Subgroup.mem_top g)
  choose e he hproj using hsurj
  refine ⟨⟨fun g => if g = 1 then 1 else e g, ?_⟩, ?_, ?_⟩
  · intro g
    by_cases hg : g = 1 <;> simp [hg, hproj]
  · change (if (1 : G) = 1 then 1 else e 1) = 1
    simp
  · intro g
    change (if g = 1 then 1 else e g) ∈ H
    by_cases hg : g = 1 <;> simp [hg, he]

private theorem extensionSubgroupCosts_nonempty (S : GroupExtension N E G) :
    ∃ n, ∃ H : Subgroup E, H.map S.rightHom = ⊤ ∧ Nat.card (H ⊓ S.rightHom.ker : Subgroup E) = n :=
  ⟨_, ⊤, Subgroup.map_top_of_surjective _ S.rightHom_surjective, rfl⟩

/-- The minimum kernel intersection size among subgroups surjecting to the quotient. -/
noncomputable def minimumExtensionMemory [Finite E] (S : GroupExtension N E G) : ℕ := by
  classical
  exact Nat.find (extensionSubgroupCosts_nonempty S)

/-- Every section's generated subgroup provides a candidate for the minimum. -/
theorem minimumExtensionMemory_le_section [Finite E] :
    minimumExtensionMemory S ≤ Nat.card (extensionMemory s) := by
  classical
  exact Nat.find_min' (extensionSubgroupCosts_nonempty S)
    ⟨Subgroup.closure (Set.range s), closure_section_map s, rfl⟩

/-- A section chosen in a minimizing subgroup attains the minimum, even if it
generates a proper subgroup of the chosen one. -/
theorem exists_section_minimumExtensionMemory [Finite E] :
    ∃ t : S.Section, t 1 = 1 ∧ Nat.card (extensionMemory t) = minimumExtensionMemory S := by
  classical
  obtain ⟨H, hH, hcard⟩ := Nat.find_spec (extensionSubgroupCosts_nonempty S)
  obtain ⟨t, ht, hmem⟩ := exists_normalized_section_in H hH
  have hle : extensionMemory t ≤ H ⊓ S.rightHom.ker :=
    inf_le_inf ((Subgroup.closure_le H).mpr (Set.range_subset_iff.mpr hmem)) le_rfl
  have hc := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
    (Subgroup.inclusion_injective hle)
  exact ⟨t, ht, le_antisymm (hc.trans_eq hcard) (minimumExtensionMemory_le_section t)⟩

/-- The minimum subgroup cost bounds every exact finite protocol, even when it
can choose its section. The minimizing section above attains it by correction. -/
theorem minimumExtensionMemory_le_protocol [Finite E] {M : Type} [Fintype M]
    (p : PrefixRegister G G E M) (h : p.Correct List.prod (fun w => (w.map s).prod)) :
    minimumExtensionMemory S ≤ Fintype.card M := by
  let := Fintype.ofFinite (extensionMemory s)
  exact (minimumExtensionMemory_le_section s).trans
    (Nat.card_eq_fintype_card.trans_le (extensionMemory_card_le s p h))

/-- A splitting generates a subgroup whose projection has trivial kernel. -/
theorem extensionMemory_card_splitting (t : S.Splitting) :
    Nat.card (extensionMemory t.toSection) = 1 := by
  have hclosure : Subgroup.closure (Set.range t.toSection) ≤ t.toMonoidHom.range :=
    (Subgroup.closure_le _).mpr (by
      rintro _ ⟨g, rfl⟩
      exact ⟨g, rfl⟩)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨1, fun k => Subtype.ext ?_⟩
  obtain ⟨g, hg⟩ := hclosure k.property.1
  have hk : S.rightHom (k : E) = 1 := k.property.2
  have hproj : S.rightHom (t.toMonoidHom g) = g := t.toSection.rightInverse_rightHom g
  have hg₁ : g = 1 := hproj.symm.trans ((congrArg S.rightHom hg).trans hk)
  change (k : E) = (1 : E)
  rw [← hg, hg₁, map_one]

/-- One state (zero extra bits) is attainable exactly when the extension splits. -/
theorem minimumExtensionMemory_eq_one_iff [Finite E] :
    minimumExtensionMemory S = 1 ↔ Nonempty S.Splitting := by
  obtain ⟨t, ht, hc⟩ := exists_section_minimumExtensionMemory (S := S)
  constructor
  · intro h
    have hsingle := (Nat.card_eq_one_iff_unique.mp (hc.trans h)).1
    refine ⟨{ toSection := t, map_one' := ht, map_mul' := ?_ }⟩
    intro g g'
    have hk := hsingle.allEq ((extensionProtocol t).step g 1 g') 1
    have he := congrArg (fun k : extensionMemory t => (k : E)) hk
    change (1 : E) * t g * t g' * (t (g * g'))⁻¹ = 1 at he
    rw [one_mul] at he
    exact (mul_inv_eq_one.mp he).symm
  · rintro ⟨u⟩
    have hpos : 0 < minimumExtensionMemory S := hc ▸ Nat.card_pos
    exact le_antisymm ((minimumExtensionMemory_le_section u.toSection).trans_eq
      (extensionMemory_card_splitting u)) hpos

end ACG.Applications
