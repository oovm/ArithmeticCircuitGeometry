import ACG.Variational
import ACG.Variational.CoordinateBox

#print axioms ACG.Variational.exists_optimal_of_finite_cover

namespace ACGTest

/-- 三端口、锚定端口 0、半径 1 的坐标盒上，连续目标取到最大值。 -/
example (f : (Fin 3 → ℝ) → ℝ) (hf : Continuous f) :
    ∃ x ∈ ACG.Variational.anchoredBox 3 ⟨0, by omega⟩ 1,
      ∀ y ∈ ACG.Variational.anchoredBox 3 ⟨0, by omega⟩ 1, f y ≤ f x :=
  ACG.Variational.exists_max_on_anchoredBox 3 ⟨0, by omega⟩ 1 (by norm_num) f hf

-- 审计入口：`variation.compact` 的公理依赖。
#print axioms ACG.Variational.exists_max_on_anchoredBox
