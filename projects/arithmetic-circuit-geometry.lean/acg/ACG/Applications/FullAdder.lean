import Mathlib

namespace ACG
namespace Applications

/-- 三输入多数函数（全加器进位）。 -/
def majority (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)

/-- 进位的算术电路等式（蓝图 §5）：`F₂` 上 `(a + c) * (b + c) + c = ab + bc + ca`。
左边是两次 XOR、一次 AND、一次 XOR 的两层结构；右边是三条 AND 相加。 -/
theorem carry_eq_bilinear (a b c : ZMod 2) :
    (a + c) * (b + c) + c = a * b + b * c + c * a := by
  revert a b c
  decide

/-- 守恒恒等式（蓝图 §5，M2 验收"逐步求和与首末值一致"）：
三个输入位之和 = 和位 + 2 × 进位位。`2 · carry` 是进位对整数和的贡献。
能否恢复原输入要检查输出是否为单射，不能从数值等式推算丢失的比特数。 -/
theorem bit_sum_conservation (a b c : Bool) :
    (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) =
      (if a ^^ b ^^ c then 1 else 0) + 2 * (if majority a b c then 1 else 0) := by
  revert a b c
  decide

/-- `(和位, 进位位)` 读数：全加器保留输出。 -/
def sumCarrier (t : Bool × Bool × Bool) : Bool × Bool :=
  let (a, b, c) := t
  (a ^^ b ^^ c, majority a b c)

/-- 读数只区分 1 的个数、不区分位置：交换前两个输入不改变 `(sum, carry)`。 -/
theorem sumCarrier_permutation_invariant (a b : Bool) :
    sumCarrier (a, b, true) = sumCarrier (b, a, true) := by
  cases a <;> cases b <;> rfl

/-- 可恢复状态严格少于输入状态：`(sum, carry)` 读数不是单射，
`(1,0,0)` 与 `(0,1,0)` 给出相同读数。 -/
theorem sumCarrier_not_injective : ¬Function.Injective sumCarrier := by
  intro h
  have h1 : sumCarrier (true, false, false) = sumCarrier (false, true, false) := rfl
  exact Bool.noConfusion (congrArg Prod.fst (h h1))

end Applications
end ACG
