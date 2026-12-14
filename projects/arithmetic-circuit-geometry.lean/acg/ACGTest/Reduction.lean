import ACG

namespace ACGTest

open ACG ACG.Protocol

/-- 闭包单调性在两轴模型上的具体使用：原语 `(2,1) ⊑ (1,1) ∥ (1,0)` 生成的
任意推导链上，权重尺子读数单调。 -/
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (TwoAxis.rulerWeighted t ht) (⟨2, 1⟩ : TwoAxis) ≤
      (TwoAxis.rulerWeighted t ht) (⟨1, 1⟩ * ⟨1, 0⟩) := by
  set S := TwoAxis.rulerWeighted t ht with hS
  set G : TwoAxis → TwoAxis → Prop :=
    fun x y => x = (⟨2, 1⟩ : TwoAxis) ∧ y = ⟨1, 1⟩ * ⟨1, 0⟩ with hGdef
  have hG : ∀ x y, G x y → S x ≤ S y := by
    intro x y ⟨hx, hy⟩
    subst hx
    subst hy
    show S (⟨2, 1⟩ : TwoAxis) ≤ S (⟨1, 1⟩ * ⟨1, 0⟩)
    have hprod : ((⟨1, 1⟩ : TwoAxis) * ⟨1, 0⟩) = ⟨2, 1⟩ := rfl
    rw [hprod]
  exact ruler_monotone_closure S hG _ _ (SimulClosure.primitive ⟨rfl, rfl⟩)

-- 审计入口：闭包提升定理的公理依赖。
#print axioms ACG.Protocol.ruler_monotone_closure

#print axioms ACG.Protocol.routing_spectrum_le
