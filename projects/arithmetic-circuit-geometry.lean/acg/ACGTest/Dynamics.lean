import ACG

namespace ACGTest

/-- 具体链：`(2,2) → (1,1) → (1,1)`，第一步耗散 1 比特（权重尺子 t=1/2）。 -/
private def chainDemo : ACG.Dynamics.Chain ACG.TwoAxis where
  X := fun n => if n = 0 then (⟨2, 2⟩ : ACG.TwoAxis) else ⟨1, 1⟩
  step := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · show (⟨1, 1⟩ : ACG.TwoAxis) ≤ ⟨2, 2⟩
      exact ⟨Nat.le_of_lt (by decide), Nat.le_of_lt (by decide)⟩
    · have h1 : ¬(i + 1 = 0) := by omega
      have h0 : ¬(i = 0) := by omega
      rw [if_neg h1, if_neg h0]

/-- 望远镜恒等式在实例上成立：终值 1 加累计耗散 1 等于初值 2。 -/
example :
    let S : ACG.Ruler ACG.TwoAxis := ACG.TwoAxis.rulerWeighted (1 / 2) ⟨by norm_num, by norm_num⟩
    S (chainDemo.X 3) + ∑ i ∈ Finset.range 3, ACG.Dynamics.dissipation S chainDemo i =
        S (chainDemo.X 0) :=
  ACG.Dynamics.dissipation_identity
    (S := ACG.TwoAxis.rulerWeighted (1 / 2) ⟨by norm_num, by norm_num⟩) (c := chainDemo) (N := 3)

-- 审计入口：`dynamics.chain` 的公理依赖。
#print axioms ACG.Dynamics.dissipation_identity

#print axioms ACG.Dynamics.candidate_excluded
