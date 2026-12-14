import ACG.Protocol.PrefixRegister
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.OrderOfElement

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

end ACG.Applications
