import Mathlib

namespace ACG
namespace Protocol

/-- 单轮确定性单向协议（蓝图 §4 首版片段）：左端依局部输入发一条定长消息，
右端结合本地输入与消息给出判定。消息值只能依赖发送方可见的局部输入；
单轮无历史，故编码仅是发送方输入的函数。 -/
structure OneWay (α μ : Type) where
  encode : α → μ
  decode : μ → α → Bool

/-- 协议在类型 `α` 上计算二元关系 `rel`：对所有输入对，重放结果与真值一致。 -/
def Computes (P : OneWay α μ) (rel : α → α → Bool) : Prop :=
  ∀ a b, P.decode (P.encode a) b = rel a b

end Protocol
end ACG
