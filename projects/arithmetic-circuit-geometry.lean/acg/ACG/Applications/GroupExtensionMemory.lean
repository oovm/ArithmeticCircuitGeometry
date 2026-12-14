import ACG.Protocol.PrefixRegister
import Mathlib.GroupTheory.GroupExtension.Basic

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

end ACG.Applications
