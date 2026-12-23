import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

namespace ACG
namespace Variational

/-- 坐标盒（蓝图 §6 的静态变分可行域骨架）：有限个端口坐标各自受统一半径约束。 -/
def box (k : ℕ) (R : ℝ) : Set (Fin k → ℝ) :=
  Set.pi (Set.univ : Set (Fin k)) fun _ => Set.Icc (-R) R

/-- 原点锚定：把某个端口坐标钉在原点，闭超平面与坐标盒的交。 -/
def anchoredBox (k : ℕ) (anchor : Fin k) (R : ℝ) : Set (Fin k → ℝ) :=
  {x ∈ box k R | x anchor = 0}

theorem box_compact (k : ℕ) (R : ℝ) : IsCompact (box k R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem box_nonempty (k : ℕ) (R : ℝ) (hR : 0 ≤ R) : (box k R).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  simp only [box, Set.mem_univ_pi]
  intro i
  exact ⟨by linarith, by linarith⟩

theorem anchoredBox_compact (k : ℕ) (anchor : Fin k) (R : ℝ) :
    IsCompact (anchoredBox k anchor R) :=
  (box_compact k R).inter_right
    (isClosed_eq (continuous_apply anchor) continuous_const)

theorem anchoredBox_nonempty (k : ℕ) (anchor : Fin k) (R : ℝ) (hR : 0 ≤ R) :
    (anchoredBox k anchor R).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  simp only [anchoredBox, box, Set.mem_univ_pi]
  refine ⟨?_, rfl⟩
  intro i
  exact ⟨by linarith, by linarith⟩

/-- `variation.compact`（蓝图 §6，ACGN 第 7 讲选读）：非空紧可行域上的连续目标
取到最大值。约束极值的切向导数与乘子条件、以及"最大值不自动给出环境梯度
为零"的告诫，属于后续独立命题。 -/
theorem exists_max_on_anchoredBox (k : ℕ) (anchor : Fin k) (R : ℝ) (hR : 0 ≤ R)
    (f : (Fin k → ℝ) → ℝ) (hf : Continuous f) :
    ∃ x ∈ anchoredBox k anchor R, ∀ y ∈ anchoredBox k anchor R, f y ≤ f x :=
  (anchoredBox_compact k anchor R).exists_isMaxOn (anchoredBox_nonempty k anchor R hR)
    hf.continuousOn

end Variational
end ACG
