import ACG.Protocol.AnswerRows
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

namespace ACG.Applications.GroupQuery

open ACG.Protocol

variable {G X : Type} [Group G] [MulAction G X]

/-- The receiver may ask for the image of any point in the declared set. -/
def answers (B : Set X) (g : G) (b : B) : X := g • b.val

private theorem range_eq_orbit (B : Set X) :
    Set.range (answers (G := G) B) = MulAction.orbit G (fun b : B => b.val) := rfl

private theorem stabilizer_eq_fixingSubgroup (B : Set X) :
    MulAction.stabilizer G (fun b : B => b.val) = fixingSubgroup G B := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_fixingSubgroup_iff]
  exact ⟨fun h b hb => congrFun h ⟨b, hb⟩, fun h => funext fun b => h b.val b.property⟩

/-- Distinct simultaneous answer rows are counted by the pointwise stabilizer index. -/
theorem card_answers (B : Set X) :
    Nat.card (Set.range (answers (G := G) B)) = (fixingSubgroup G B).index := by
  rw [range_eq_orbit, ← stabilizer_eq_fixingSubgroup, Subgroup.index_eq_card]
  exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G (fun b : B => b.val))

/-- The index is a lower bound on used messages for every exact query protocol. -/
theorem index_le_used [Finite G] (B : Set X) {M : Type}
    (p : QueryProtocol G B X M) (h : p.Answers (answers B)) :
    (fixingSubgroup G B).index ≤ Nat.card (Set.range p.encode) := by
  rw [← card_answers B]
  exact p.card_rows_le_used_messages h

/-- Sending an answer row attains that index. -/
theorem exact_cost (B : Set X) :
    Nat.card (Set.range (QueryProtocol.sendRow (answers (G := G) B)).encode) =
      (fixingSubgroup G B).index :=
  (QueryProtocol.sendRow_card_used _).trans (card_answers B)

/-- An added question costs no extra messages exactly when every symmetry
that fixes the old questions also fixes the new point. -/
theorem free_question_iff [Finite G] (B : Set X) (x : X) :
    Nat.card (Set.range (answers (G := G) (insert x B))) =
      Nat.card (Set.range (answers (G := G) B)) ↔
    ∀ g ∈ fixingSubgroup G B, g • x = x := by
  rw [card_answers, card_answers]
  have hle : fixingSubgroup G (insert x B) ≤ fixingSubgroup G B :=
    fixingSubgroup_antitone G X (Set.subset_insert x B)
  constructor
  · intro he g hg
    have hEq : fixingSubgroup G (insert x B) = fixingSubgroup G B := by
      by_contra hne
      exact (ne_of_gt (Subgroup.index_strictAnti (lt_of_le_of_ne hle hne))) he
    have hm : g ∈ fixingSubgroup G (insert x B) := hEq.symm ▸ hg
    exact (mem_fixingSubgroup_iff G).mp hm x (Set.mem_insert x B)
  · intro h
    have hge : fixingSubgroup G B ≤ fixingSubgroup G (insert x B) := by
      intro g hg
      apply (mem_fixingSubgroup_iff G).mpr
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact h g hg
      · exact (mem_fixingSubgroup_iff G).mp hg y hy
    rw [le_antisymm hle hge]

end ACG.Applications.GroupQuery
