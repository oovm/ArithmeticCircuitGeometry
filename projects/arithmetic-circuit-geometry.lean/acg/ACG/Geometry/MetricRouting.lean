import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace ACG
namespace Geometry

/-- 伪度量（蓝图 §4）：非负、自等为零、对称、满足三角不等式的距离读数。
不同点距离严格为正才是度量；中转约束本身不要求欧氏性。 -/
structure PseudoMetric (α : Type u) where
  dist : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- `geometry.star.three`（蓝图 §4，ACGN 第 4 讲）：对任意伪度量与三个终端
`a, b, c`，把三条经 `o` 中转的三角不等式相加，得半周长下界

`(d(a,b) + d(b,c) + d(c,a)) / 2 ≤ d(a,o) + d(b,o) + d(c,o)`。

这一步只检查星形连接；推广到生成树与最小子树另立命题。 -/
theorem star_three (d : PseudoMetric α) (a b c o : α) :
    (d.dist a b + d.dist b c + d.dist c a) / 2 ≤ d.dist a o + d.dist b o + d.dist c o := by
  have h1 := d.triangle a o b
  have h2 := d.triangle b o c
  have h3 := d.triangle c o a
  rw [d.symm o b] at h1
  rw [d.symm o c] at h2
  rw [d.symm o a] at h3
  linarith

/-- 只需三条经指定端口中转的不等式和相应的反向等式，无需假设全局伪度量。 -/
theorem star_three_of_le {α : Type u} (d : α → α → ℝ) (a b c o : α)
    (h1 : d a b ≤ d a o + d o b)
    (h2 : d b c ≤ d b o + d o c)
    (h3 : d c a ≤ d c o + d o a)
    (hsym : d o b = d b o ∧ d o c = d c o ∧ d o a = d a o) :
    (d a b + d b c + d c a) / 2 ≤ d a o + d b o + d c o := by
  rw [hsym.1] at h1
  rw [hsym.2.1] at h2
  rw [hsym.2.2] at h3
  linarith

end Geometry
end ACG
