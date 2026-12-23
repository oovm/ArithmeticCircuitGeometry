import ACG

namespace ACGTest

open ACG ACG.Protocol

-- A receiver who observes only parity cannot recover the first bit.
example : ¬ Determines (fun p : Bool × Bool => xor p.1 p.2) Prod.fst := by
  intro h
  exact Bool.false_ne_true (h (x := (false, false)) (x' := (true, true)) rfl)

#print axioms ACG.Protocol.determines_iff_decoder
#print axioms ACG.Protocol.determines_three_copies
#print axioms ACG.Protocol.QueryProtocol.determines_row

/-- 闭包单调性在两轴模型上的具体使用：原语 `(2,1) ⊑ (1,1) ∥ (1,0)` 生成的
任意推导链上，加权熵函数单调。 -/
example (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (TwoAxis.weightedEntropyFunction t ht) (⟨2, 1⟩ : TwoAxis) ≤
      (TwoAxis.weightedEntropyFunction t ht) (⟨1, 1⟩ * ⟨1, 0⟩) := by
  set S := TwoAxis.weightedEntropyFunction t ht with hS
  set G : TwoAxis → TwoAxis → Prop :=
    fun x y => x = (⟨2, 1⟩ : TwoAxis) ∧ y = ⟨1, 1⟩ * ⟨1, 0⟩ with hGdef
  have hG : ∀ x y, G x y → S x ≤ S y := by
    intro x y ⟨hx, hy⟩
    subst hx
    subst hy
    show S (⟨2, 1⟩ : TwoAxis) ≤ S (⟨1, 1⟩ * ⟨1, 0⟩)
    have hprod : ((⟨1, 1⟩ : TwoAxis) * ⟨1, 0⟩) = ⟨2, 1⟩ := rfl
    rw [hprod]
  exact entropy_monotone_closure S hG _ _ (SimulClosure.primitive ⟨rfl, rfl⟩)

-- 审计入口：闭包提升定理的公理依赖。
#print axioms ACG.Protocol.entropy_monotone_closure

#print axioms ACG.Protocol.routing_spectrum_le
