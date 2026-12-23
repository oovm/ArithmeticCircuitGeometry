import Mathlib.Data.Set.Function

namespace ACG.Protocol

variable {X V W Y : Type*}

/-- The interface exposes exactly `view x`. Only distinguishable records can
require different outputs. No communication or auxiliary input is implicit. -/
def Determines (view : X → V) (target : X → Y) : Prop :=
  ∀ ⦃x x'⦄, view x = view x' → target x = target x'

/-- Exact deterministic recovery with unrestricted local computation.
The decoder only needs to be defined on records that actually occur. -/
theorem determines_iff_decoder (view : X → V) (target : X → Y) :
    Determines view target ↔
      ∃ decode : Set.range view → Y, ∀ x, decode ⟨view x, x, rfl⟩ = target x := by
  constructor
  · intro h
    refine ⟨fun v => target (Classical.choose v.property), fun x => ?_⟩
    exact h (Classical.choose_spec (show ∃ y, view y = view x from ⟨x, rfl⟩))
  · rintro ⟨decode, hd⟩ x y he
    rw [← hd x, ← hd y]
    exact congrArg decode (Subtype.ext he)

/-- Postprocessing a record cannot reveal distinctions absent from it. -/
theorem Determines.of_postprocess {view : X → V} {target : X → Y} {f : V → W}
    (h : Determines (f ∘ view) target) : Determines view target :=
  fun _ _ e => h (congrArg f e)

/-- Repeating a record at three outputs adds no distinguishable inputs. -/
theorem determines_three_copies (view : X → V) (target : X → Y) :
    Determines (fun x => (view x, view x, view x)) target ↔ Determines view target := by
  constructor
  · intro h
    exact Determines.of_postprocess (f := fun v => (v, v, v)) h
  · intro h x y e
    exact h (congrArg Prod.fst e)

end ACG.Protocol
