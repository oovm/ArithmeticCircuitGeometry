import ACG

namespace ACGTest

/-- 具体链：`(2,2) → (1,1) → (1,1)`，取 t=1/2 的加权熵函数，第一步熵值从 2 降至 1。 -/
private def chainDemo : ACG.Dynamics.Chain ACG.TwoAxis where
  X := fun n => if n = 0 then (⟨2, 2⟩ : ACG.TwoAxis) else ⟨1, 1⟩
  step := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · show (⟨1, 1⟩ : ACG.TwoAxis) ≤ ⟨2, 2⟩
      exact ⟨Nat.le_of_lt (by decide), Nat.le_of_lt (by decide)⟩
    · simp [hi.ne']

/-- 望远镜恒等式在实例上成立：终值 1 加累计耗散 1 等于初值 2。 -/
example :
    let S : ACG.EntropyFunction ACG.TwoAxis := ACG.TwoAxis.weightedEntropyFunction (1 / 2) ⟨by norm_num, by norm_num⟩
    S (chainDemo.X 3) + ∑ i ∈ Finset.range 3, ACG.Dynamics.dissipation S chainDemo i =
        S (chainDemo.X 0) :=
  ACG.Dynamics.dissipation_identity
    (S := ACG.TwoAxis.weightedEntropyFunction (1 / 2) ⟨by norm_num, by norm_num⟩) (c := chainDemo) (N := 3)

-- 审计入口：`dynamics.chain` 的公理依赖。
#print axioms ACG.Dynamics.dissipation_identity

#print axioms ACG.Dynamics.candidate_excluded
