import ACG.Applications.MasonStothers

open Polynomial

namespace ACGTest

/-- 具体实例：`F₂` 上 `A = X²+1`、`B = X³`，`W = A'B - AB'` 次数至多 `2+3-1 = 4`。 -/
example :
    (ACG.Applications.masonW (X ^ 2 + 1 : (ZMod 2)[X]) (X ^ 3)).natDegree ≤ 4 := by
  have ha : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by norm_num
  have hb : (X ^ 3 : (ZMod 2)[X]).natDegree = 3 := by norm_num
  have h := ACG.Applications.masonW_natDegree_bound
    (A := (X ^ 2 + 1 : (ZMod 2)[X])) (B := X ^ 3) (by omega) (by omega)
  omega

-- 审计入口：`mason.degree` 的公理依赖。
#print axioms ACG.Applications.masonW_natDegree_bound

#print axioms ACG.Applications.mason_multiplicity_bound

#print axioms ACG.Applications.pow_sub_one_dvd_derivative
