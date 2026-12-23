import ACG.Algebra.PreorderedMonoid

namespace ACG
namespace Protocol

/-- 协议原语生成下的模拟闭包（蓝图 §1）：`G x y` 读作"原语允许用 `y` 实现 `x`"。
闭包加入自反、传递与并行上下文；条件分支、子电路输出复用、反馈和随机混合等构造规则
必须逐条补充并分别验证保持所需不等式，不得默认封闭。 -/
inductive SimulClosure {R : Type u} [ResourceTheory R] (G : R → R → Prop) : R → R → Prop where
  | primitive {x y} : G x y → SimulClosure G x y
  | refl (x : R) : SimulClosure G x x
  | trans {x y z : R} : SimulClosure G x y → SimulClosure G y z → SimulClosure G x z
  | parallelLeft {x y z : R} : SimulClosure G x y → SimulClosure G (z * x) (z * y)
  | parallelRight {x y z : R} : SimulClosure G x y → SimulClosure G (x * z) (y * z)

/-- 单调性提升（蓝图 §1 基本命题的生成推导形式）：熵函数对每条原语单调，
则对整个闭包单调——"对所有协议验证"归结为"对生成规则验证"。 -/
theorem entropy_monotone_closure {R : Type u} [ResourceTheory R] (S : EntropyFunction R)
    {G : R → R → Prop} (hG : ∀ x y, G x y → S x ≤ S y) :
    ∀ x y, SimulClosure G x y → S x ≤ S y := by
  intro x y h
  induction h with
  | primitive hy => exact hG _ _ hy
  | refl => exact le_refl _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | parallelLeft _ ih =>
    rw [S.map_mul', S.map_mul']
    exact add_le_add (le_refl _) ih
  | parallelRight _ ih =>
    rw [S.map_mul', S.map_mul']
    exact add_le_add ih (le_refl _)

/-- 路由实例（蓝图 §4）：协议准许顺序使用 `C_pq`、`C_qr` 并以 `q` 转发时，
合法谱读数满足三角不等式 `S C_pr ≤ S C_pq + S C_qr`。
原语 `C_pr ⊑ C_pq ∥ C_qr` 在信道模型上的单调性验证归协议语义层；
单轮同步且不能先等第一条消息再转发时，该原语不成立，不可套用本推论。 -/
theorem routing_spectrum_le {R : Type u} [ResourceTheory R] {α : Type v} (S : EntropyFunction R)
    (C : α → α → R) (hrelay : ∀ p q r : α, C p r ≤ C p q * C q r) (p q r : α) :
    S (C p r) ≤ S (C p q) + S (C q r) := by
  have h := S.monotone' (hrelay p q r)
  rw [S.map_mul'] at h
  exact h

end Protocol
end ACG
