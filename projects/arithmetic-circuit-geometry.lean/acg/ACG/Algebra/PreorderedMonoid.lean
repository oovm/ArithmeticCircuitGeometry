import Mathlib.Basic.Real.Basic
import ACG.Foundation.Order

namespace ACG

/-- 资源理论（蓝图 §1）：资源上的预序 `⊑`，并行组合构成幺半群（单位 `1` 即空资源 `I`），
预序与并行左乘相容，并指定标准资源 `U`。`X ≤ Y` 读作“在给定协议下能用 `Y` 实现 `X`”。 -/
class ResourceTheory (R : Type u) extends Monoid R, Preorder R where
  mul_le_mul_left' : ∀ a b : R, a ≤ b → ∀ c : R, c * a ≤ c * b
  U : R

open ResourceTheory

/-- 熵函数：单调、并行可加、在标准资源上归一化的实值读数。 -/
structure Entropy (R : Type u) [ResourceTheory R] where
  toFun : R → ℝ
  map_one' : toFun (1 : R) = 0
  map_U' : toFun U = 1
  monotone' : Monotone toFun
  map_mul' : ∀ x y, toFun (x * y) = toFun x + toFun y

variable {R : Type u} [ResourceTheory R]

instance : CoeFun (Entropy R) (fun _ => R → ℝ) := ⟨Entropy.toFun⟩

namespace Entropy
variable (S : Entropy R)

theorem map_pow (x : R) : ∀ n : ℕ, S (x ^ n) = (n : ℝ) * S x := by
  intro n
  induction n with
  | zero => rw [pow_zero, S.map_one']; simp
  | succ n ih =>
    rw [pow_succ, S.map_mul', ih, Nat.cast_add, Nat.cast_one]
    ring

/-- 基本命题（蓝图 §1）：`X ⊑ Y ∥ U^{∥ b}` 蕴含 `b ≥ S X - S Y`。 -/
theorem cost_lower_bound {X Y : R} {b : ℕ} (h : X ≤ Y * (U : R) ^ b) :
    (b : ℝ) ≥ S X - S Y := by
  have := S.monotone' h
  rw [S.map_mul', S.map_pow, S.map_U', mul_one] at this
  rw [cost_ge_iff]
  exact this

/-- 反向夹逼：`U^{∥ b} ⊑ X` 蕴含 `b ≤ S X`。 -/
theorem le_cost_of_pow_le {X : R} {b : ℕ} (h : (U : R) ^ b ≤ X) : (b : ℝ) ≤ S X := by
  have := S.monotone' h
  rwa [S.map_pow, S.map_U', mul_one] at this

/-- 夹逼界：`U^{∥ l} ⊑ X^{∥ n} ⊑ U^{∥ u}` 时 `l / n ≤ S X ≤ u / n`。 -/
theorem bounds_of_squeeze {X : R} {l u n : ℕ} (hn : 0 < n)
    (hl : (U : R) ^ l ≤ X ^ n) (hu : X ^ n ≤ (U : R) ^ u) :
    (l : ℝ) / n ≤ S X ∧ S X ≤ (u : ℝ) / n := by
  have h1 : S ((U : R) ^ l) ≤ S (X ^ n) := S.monotone' hl
  have h2 : S (X ^ n) ≤ S ((U : R) ^ u) := S.monotone' hu
  rw [S.map_pow, S.map_pow, S.map_U'] at h1 h2
  simp only [mul_one] at h1 h2
  refine ⟨(div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_, (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_⟩ <;>
    linarith

end Entropy

end ACG
