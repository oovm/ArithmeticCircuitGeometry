import Mathlib

open Polynomial

namespace ACG
namespace Applications

/-- 辅助多项式 `W = A'B - AB'`（蓝图 §5）：三种写法 `A'B - AB'`、`A'C - AC'`、
`BC' - B'C` 由 `A + B = C` 互推，正特征下须逐例检查 `W ≠ 0`。 -/
noncomputable def masonW {K : Type*} [Field K] (A B : K[X]) : K[X] :=
  A.derivative * B - A * B.derivative

/-- 次数上界（Mason–Stothers 右半边）：非常数 `A, B` 时 `deg W ≤ deg A + deg B - 1`。
导数次数引理 `natDegree_derivative_le` 在正特征下同样成立（零导数走截断减），
因此不需要可分性假设；`W = 0` 时左边按空多项式约定为 `0`，不等式仍真。 -/
theorem masonW_natDegree_bound {K : Type*} [Field K] (A B : K[X])
    (ha : 1 ≤ A.natDegree) (hb : 1 ≤ B.natDegree) :
    (masonW A B).natDegree ≤ A.natDegree + B.natDegree - 1 := by
  have h1 : (A.derivative * B).natDegree ≤ (A.natDegree - 1) + B.natDegree :=
    (natDegree_mul_le (p := A.derivative) (q := B)).trans
      (Nat.add_le_add_right (natDegree_derivative_le A) B.natDegree)
  have h2 : (A * B.derivative).natDegree ≤ A.natDegree + (B.natDegree - 1) :=
    (natDegree_mul_le (p := A) (q := B.derivative)).trans
      (Nat.add_le_add_left (natDegree_derivative_le B) A.natDegree)
  show (A.derivative * B - A * B.derivative).natDegree ≤ _
  refine (natDegree_sub_le (p := A.derivative * B) (q := A * B.derivative)).trans ?_
  refine max_le ?_ ?_
  · exact h1.trans (by omega)
  · exact h2.trans (by omega)

/-- 三种写法之一：`W(A, A+B) = W(A, B)`，即 `W = A'C - AC'`（`C = A + B`）。
重标为最大次数者的约定在应用时另行处理，这里只登记代数恒等式。 -/
theorem masonW_alt {K : Type*} [Field K] (A B : K[X]) :
    masonW A (A + B) = masonW A B := by
  unfold masonW
  rw [Polynomial.derivative_add]
  ring

end Applications
end ACG
