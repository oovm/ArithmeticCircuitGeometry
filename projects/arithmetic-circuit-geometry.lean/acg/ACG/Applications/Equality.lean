import Mathlib
import ACG.Protocol.OneWay

namespace ACG
namespace Applications

open Protocol

/-- 相等性任务 `eq.bits` 的协议语义：输入类型上的相等判定。 -/
def eqRel (α : Type) [DecidableEq α] : α → α → Bool := fun a b => decide (a = b)

/-- 碰撞即失败（蓝图 §1，工程文档 §3）：两条不同输入发出同一消息时，
任何解码器都会在其中一个运行上出错——这是"独立枚举全部编码均存在碰撞"
的一般化，不依赖具体规模。 -/
theorem collision_fails {α μ : Type} [DecidableEq α] (P : OneWay α μ)
    {a1 a2 : α} (he : P.encode a1 = P.encode a2) (h : Computes P (eqRel α)) : a1 = a2 := by
  by_contra hne
  have h1 := h a1 a1
  have h2 := h a2 a1
  have e1 : eqRel α a1 a1 = (true : Bool) := by simp [eqRel]
  have e2 : eqRel α a2 a1 = (false : Bool) := by
    rw [eqRel, decide_eq_false]
    exact fun hh => hne hh.symm
  rw [e1] at h1
  rw [e2, ← he] at h2
  exact Bool.noConfusion (h1.symm.trans h2)

/-- 编码必为单射：精确计算相等性的单向协议，编码把不同输入送到不同消息。 -/
theorem encode_injective {α μ : Type} [DecidableEq α] (P : OneWay α μ)
    (h : Computes P (eqRel α)) : Function.Injective P.encode :=
  fun _ _ he => collision_fails P he h

/-- `protocol.eq.oneway`（一般下界）：有限输入集上精确计算相等性，
消息种数不少于输入种数。 -/
theorem card_message_ge_card_input {α μ : Type} [DecidableEq α] [Fintype α] [Fintype μ]
    (P : OneWay α μ) (h : Computes P (eqRel α)) :
    Fintype.card α ≤ Fintype.card μ :=
  Fintype.card_le_of_injective P.encode (encode_injective P h)

/-- 定长代价下界：`n` 位输入的相等性协议最坏至少 `n` 比特消息。 -/
theorem bits_ge_width (n μbits : ℕ)
    (P : OneWay (Fin n → Bool) (Fin μbits → Bool)) (h : Computes P (eqRel _)) : n ≤ μbits := by
  have hcard := card_message_ge_card_input P h
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard

/-- 侧信道构造：直接发送输入，消息空间即输入空间。 -/
def sendAll (α : Type) [DecidableEq α] : OneWay α α where
  encode := fun a => a
  decode := fun m b => decide (m = b)

/-- 侧信道正确性：直接发送达到下界。 -/
theorem sendAll_computes (α : Type) [DecidableEq α] : Computes (sendAll α) (eqRel α) :=
  fun _ _ => rfl

/-- 精确代价：`n` 位相等性的最坏定长消息恰为 `n` 比特——下界与构造相遇。 -/
theorem eq_exact_cost (n : ℕ) :
    (∃ P : OneWay (Fin n → Bool) (Fin n → Bool), Computes P (eqRel _)) ∧
      (∀ μbits : ℕ,
        (∃ P : OneWay (Fin n → Bool) (Fin μbits → Bool), Computes P (eqRel _)) → n ≤ μbits) := by
  refine ⟨⟨sendAll _, sendAll_computes (Fin n → Bool)⟩, ?_⟩
  intro μbits ⟨P, hP⟩
  exact bits_ge_width n μbits P hP

end Applications
end ACG
