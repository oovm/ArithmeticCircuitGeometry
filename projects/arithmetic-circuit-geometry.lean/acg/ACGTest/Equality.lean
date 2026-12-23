import ACG.Applications.Equality

namespace ACGTest

open ACG.Protocol

/-- 三语言验收用例的 Lean 侧：两位相等性精确代价为 2 比特。 -/
example :
    (∃ P : OneWay (Fin 2 → Bool) (Fin 2 → Bool), Computes P (ACG.Applications.eqRel _)) ∧
      (∀ μbits : ℕ,
        (∃ P : OneWay (Fin 2 → Bool) (Fin μbits → Bool),
            Computes P (ACG.Applications.eqRel _)) → 2 ≤ μbits) :=
  ACG.Applications.eq_exact_cost 2

-- 审计入口：`protocol.eq.oneway` 的公理依赖。
#print axioms ACG.Applications.bits_ge_width

#print axioms ACG.Applications.eq_exact_cost
