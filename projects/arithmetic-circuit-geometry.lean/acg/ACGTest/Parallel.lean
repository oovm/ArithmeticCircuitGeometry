import ACG

namespace ACGTest

/-- 两轴模型的并行闭包：换序、单位、结合都在双向免费转换等价类中。 -/
example :
    ACG.FreeEquiv (⟨2, 1⟩ : ACG.TwoAxis)
      ((⟨1, 0⟩ : ACG.TwoAxis) * ⟨0, 1⟩ * ⟨1, 0⟩) :=
  ⟨⟨Nat.le_refl 2, Nat.le_refl 1⟩, ⟨Nat.le_refl 2, Nat.le_refl 1⟩⟩

/-- 并行上下文替换：`parallel_le_parallel` 把两侧替换合成一步。 -/
example (a b c d : ACG.TwoAxis) (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  ACG.parallel_le_parallel hab hcd

-- 审计入口：并行闭包引理的公理依赖。
#print axioms ACG.freeEquiv_mul

#print axioms ACG.parallel_le_parallel
