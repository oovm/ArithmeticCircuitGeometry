import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Finite.Range
import ACG.Protocol.Observation

namespace ACG.Protocol

/-- The sender commits to a message before learning the receiver's question. -/
structure QueryProtocol (Input Question Answer Message : Type) where
  encode : Input → Message
  decode : Message → Question → Answer

namespace QueryProtocol

variable {I Q A M : Type}

/-- Exact correctness for every input and question. -/
def Answers (p : QueryProtocol I Q A M) (task : I → Q → A) : Prop :=
  ∀ i q, p.decode (p.encode i) q = task i q

/-- Equal messages imply equal answers to every later question. -/
theorem row_eq_of_encode_eq (p : QueryProtocol I Q A M) {task : I → Q → A}
    (h : p.Answers task) {i j : I} (hm : p.encode i = p.encode j) : task i = task j := by
  funext q
  rw [← h i q, ← h j q, hm]

/-- A single message must determine the whole answer row, even when only
one question is asked in each run. -/
theorem determines_row (p : QueryProtocol I Q A M) {task : I → Q → A}
    (h : p.Answers task) : Determines p.encode task :=
  fun _ _ he => p.row_eq_of_encode_eq h he

/-- Decoding every question maps the used messages onto the distinct answer rows. -/
def rowOfMessage (p : QueryProtocol I Q A M) {task : I → Q → A}
    (h : p.Answers task) : Set.range p.encode → Set.range task :=
  fun m => ⟨p.decode m.val, by
    obtain ⟨i, hi⟩ := m.property
    exact ⟨i, funext fun q => (h i q).symm.trans (congrArg (fun t => p.decode t q) hi)⟩⟩

theorem rowOfMessage_surjective (p : QueryProtocol I Q A M) {task : I → Q → A}
    (h : p.Answers task) : Function.Surjective (p.rowOfMessage h) := by
  rintro ⟨_, i, rfl⟩
  exact ⟨⟨p.encode i, i, rfl⟩, Subtype.ext (funext (h i))⟩

/-- The bound counts used messages, even when the declared alphabet is larger. -/
theorem card_rows_le_used_messages [Finite I] (p : QueryProtocol I Q A M)
    {task : I → Q → A} (h : p.Answers task) :
    Nat.card (Set.range task) ≤ Nat.card (Set.range p.encode) := by
  classical
  let _ := Fintype.ofFinite (Set.range task)
  let _ := Fintype.ofFinite (Set.range p.encode)
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective _ (p.rowOfMessage_surjective h)

/-- Sending the row itself attains the bound; the decoder just evaluates it. -/
def sendRow (task : I → Q → A) : QueryProtocol I Q A (Set.range task) where
  encode i := ⟨task i, i, rfl⟩
  decode row q := row.val q

theorem sendRow_answers (task : I → Q → A) : (sendRow task).Answers task :=
  fun _ _ => rfl

theorem sendRow_card_used (task : I → Q → A) :
    Nat.card (Set.range (sendRow task).encode) = Nat.card (Set.range task) := by
  apply Nat.card_congr
  apply Equiv.ofBijective Subtype.val
  refine ⟨Subtype.val_injective, ?_⟩
  rintro ⟨_, i, rfl⟩
  exact ⟨⟨(sendRow task).encode i, i, rfl⟩, rfl⟩

end QueryProtocol
end ACG.Protocol
