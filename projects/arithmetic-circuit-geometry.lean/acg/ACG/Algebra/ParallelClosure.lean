import ACG.Algebra.PreorderedMonoid

namespace ACG

/-- 并行闭包（蓝图 §1）：并排执行保持合法性时才有并行相容性。
交换性把换序、重括号与单位的双向模拟统一为预序上的常规论证。 -/
class CommResourceTheory (R : Type u) extends ResourceTheory R where
  mul_comm : ∀ a b : R, a * b = b * a

variable {R : Type u} [CommResourceTheory R]

theorem acg_mul_comm (a b : R) : a * b = b * a := CommResourceTheory.mul_comm a b

theorem parallel_le_left {a b : R} (h : a ≤ b) (c : R) : c * a ≤ c * b :=
  ResourceTheory.mul_le_mul_left' a b h c

theorem parallel_le_right {a b : R} (h : a ≤ b) (c : R) : a * c ≤ b * c := by
  have key := parallel_le_left h c
  rw [acg_mul_comm c a, acg_mul_comm c b] at key
  exact key

/-- 并行上下文：`⊑` 与 `∥` 构成有序结构，两侧可同时替换。 -/
theorem parallel_le_parallel {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (parallel_le_right hab c).trans (parallel_le_left hcd b)

/-- 双向免费转换：`x ≡ y` 当且仅当互相可模拟。换序与结合律在等价类中成立。 -/
def FreeEquiv (x y : R) : Prop := x ≤ y ∧ y ≤ x

theorem freeEquiv_refl (x : R) : FreeEquiv x x := ⟨le_refl x, le_refl x⟩

theorem freeEquiv_symm {x y : R} (h : FreeEquiv x y) : FreeEquiv y x := ⟨h.2, h.1⟩

theorem freeEquiv_trans {x y z : R} (hxy : FreeEquiv x y) (hyz : FreeEquiv y z) :
    FreeEquiv x z := ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩

/-- 免费换序：并行在等价类中可交换。 -/
theorem freeEquiv_mul_comm (x y : R) : FreeEquiv (x * y) (y * x) :=
  ⟨le_of_eq (acg_mul_comm x y), le_of_eq (acg_mul_comm y x)⟩

/-- 免费单位：空资源并行不改变资源。 -/
theorem freeEquiv_one_mul (x : R) : FreeEquiv (1 * x) x :=
  ⟨le_of_eq (one_mul x), le_of_eq (one_mul x).symm⟩

/-- 免费结合：重括号在等价类中成立。 -/
theorem freeEquiv_mul_assoc (x y z : R) : FreeEquiv ((x * y) * z) (x * (y * z)) :=
  ⟨le_of_eq (mul_assoc x y z), le_of_eq (mul_assoc x y z).symm⟩

/-- 同余：等价关系与并行相容，支撑"先取等价类再谈预序"的路线。 -/
theorem freeEquiv_mul {a b c d : R} (ha : FreeEquiv a b) (hc : FreeEquiv c d) :
    FreeEquiv (a * c) (b * d) :=
  ⟨parallel_le_parallel ha.1 hc.1, parallel_le_parallel ha.2 hc.2⟩

end ACG
