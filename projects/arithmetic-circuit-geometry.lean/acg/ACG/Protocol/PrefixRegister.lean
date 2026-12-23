import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

namespace ACG.Protocol

/-- One pass with a prescribed free register. The transition reads the old
register and the next input; output may be requested after any prefix. -/
structure PrefixRegister (Input Register Output Memory : Type) where
  initial : Memory
  step : Register → Memory → Input → Memory
  read : Register → Memory → Output

namespace PrefixRegister

variable {I R O M : Type}

/-- Only the additional memory is stored by the protocol. The register value
at each step is supplied by the prescribed function on the prefix. -/
def state (p : PrefixRegister I R O M) (base : List I → R) (word : List I) : M :=
  List.reverseRecOn word p.initial (fun prior i state => p.step (base prior) state i)

@[simp] theorem state_nil (p : PrefixRegister I R O M) (base : List I → R) :
    p.state base [] = p.initial := by simp [state]

@[simp] theorem state_append_singleton (p : PrefixRegister I R O M)
    (base : List I → R) (word : List I) (i : I) :
    p.state base (word ++ [i]) = p.step (base word) (p.state base word) i := by
  simp [state]

/-- The same machine must work at every stopping point, including the empty prefix. -/
def Correct (p : PrefixRegister I R O M) (base : List I → R) (target : List I → O) : Prop :=
  ∀ word, p.read (base word) (p.state base word) = target word

/-- Pairwise distinct reachable outputs at a single free register value require
pairwise distinct memory states. The index type need not enumerate all prefixes. -/
theorem card_le_memory [Fintype M] {Witness : Type} [Fintype Witness]
    (p : PrefixRegister I R O M) {base : List I → R} {target : List I → O}
    (h : p.Correct base target) (r : R) (words : Witness → List I)
    (hr : ∀ i, base (words i) = r) (ho : Function.Injective (target ∘ words)) :
    Fintype.card Witness ≤ Fintype.card M := by
  apply Fintype.card_le_of_injective (fun i => p.state base (words i))
  intro i j hm
  apply ho
  change target (words i) = target (words j)
  rw [← h (words i), ← h (words j), hr i, hr j]
  change p.state base (words i) = p.state base (words j) at hm
  rw [hm]

end PrefixRegister
end ACG.Protocol
