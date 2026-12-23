import Mathlib.Tactic.NormNum
import ACG.Algebra.PreorderedMonoid
import ACG.Algebra.ParallelClosure

namespace ACG

open ResourceTheory

/-- 固定资源 `X` 的熵值集合（蓝图 §3）：让 `S` 遍历所有熵函数，收集 `S X`。 -/
def Spectrum (R : Type u) [ResourceTheory R] (X : R) : Set ℝ :=
  Set.range fun S : EntropyFunction R => (S : R → ℝ) X

theorem mem_spectrum [ResourceTheory R] (S : EntropyFunction R) (X : R) : S X ∈ Spectrum R X :=
  ⟨S, rfl⟩

/-- 谱的逐点夹逼：`U^{∥ l} ⊑ X^{∥ n} ⊑ U^{∥ u}` 给出每个熵值落在 `[l/n, u/n]`。
有限上下确界的非空与有界另证，见 `algebra.collapse`。 -/
theorem spectrum_bounds_of_squeeze [ResourceTheory R] {X : R} {l u n : ℕ} (hn : 0 < n)
    (hl : (U : R) ^ l ≤ X ^ n) (hu : X ^ n ≤ (U : R) ^ u) :
    ∀ s ∈ Spectrum R X, (l : ℝ) / n ≤ s ∧ s ≤ (u : ℝ) / n := by
  rintro s ⟨S, rfl⟩
  exact S.bounds_of_squeeze hn hl hu

/-- 若 `U ∥ U ⊑ U`，则任何熵函数都会给出 `2 ≤ 1`，故熵函数不存在。 -/
theorem not_nonempty_entropyFunction_of_U_sq_le [ResourceTheory R] (h : (U : R) * U ≤ U) :
    ¬ Nonempty (EntropyFunction R) := by
  rintro ⟨S⟩
  have := S.monotone' h
  rw [S.map_mul', S.map_U'] at this
  norm_num at this

/-- 空谱实例（蓝图 §3）：`U ∥ U ⊑ U` 时所有资源的谱为空。 -/
theorem spectrum_empty_of_U_sq_le [ResourceTheory R] (h : (U : R) * U ≤ U) (X : R) :
    Spectrum R X = ∅ := by
  ext s
  rw [Spectrum, Set.mem_range]
  constructor
  · rintro ⟨S, -⟩
    exact absurd ⟨S⟩ (not_nonempty_entropyFunction_of_U_sq_le h)
  · intro hs
    exact hs.elim

/-- 两轴资源模型（ACGN 第 2 讲）：并行为逐分量相加，空资源为 `(0, 0)`，
标准资源 `U = (1, 1)`。 -/
structure TwoAxis where
  left : ℕ
  right : ℕ

namespace TwoAxis

def mul (x y : TwoAxis) : TwoAxis := ⟨x.left + y.left, x.right + y.right⟩
def one : TwoAxis := ⟨0, 0⟩

instance : Monoid TwoAxis where
  mul := TwoAxis.mul
  one := TwoAxis.one
  mul_assoc := by
    intro a b c
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    change TwoAxis.mul (TwoAxis.mul ⟨a1, a2⟩ ⟨b1, b2⟩) ⟨c1, c2⟩ =
      TwoAxis.mul ⟨a1, a2⟩ (TwoAxis.mul ⟨b1, b2⟩ ⟨c1, c2⟩)
    simp only [TwoAxis.mul]
    rw [TwoAxis.mk.injEq]
    constructor <;> rw [add_assoc]
  one_mul := by
    intro a
    cases a with | mk a1 a2 =>
    change TwoAxis.mul TwoAxis.one ⟨a1, a2⟩ = ⟨a1, a2⟩
    simp [TwoAxis.mul, TwoAxis.one]
  mul_one := by
    intro a
    cases a with | mk a1 a2 =>
    change TwoAxis.mul ⟨a1, a2⟩ TwoAxis.one = ⟨a1, a2⟩
    simp [TwoAxis.mul, TwoAxis.one]

instance : Preorder TwoAxis where
  le x y := x.left ≤ y.left ∧ x.right ≤ y.right
  le_refl a := ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans a b c := fun h k => ⟨Nat.le_trans h.1 k.1, Nat.le_trans h.2 k.2⟩

instance : ResourceTheory TwoAxis where
  U := ⟨1, 1⟩
  mul_le_mul_left' := by
    intro a b h c
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases c with | mk c1 c2 =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨Nat.add_le_add_left h1 c1, Nat.add_le_add_left h2 c2⟩

instance : CommResourceTheory TwoAxis where
  mul_comm := fun x y => by
    cases x with | mk x1 x2 =>
    cases y with | mk y1 y2 =>
    show TwoAxis.mul ⟨x1, x2⟩ ⟨y1, y2⟩ = TwoAxis.mul ⟨y1, y2⟩ ⟨x1, x2⟩
    simp [TwoAxis.mul, add_comm]

@[simp] lemma mul_left (x y : TwoAxis) : (x * y).left = x.left + y.left := rfl
@[simp] lemma mul_right (x y : TwoAxis) : (x * y).right = x.right + y.right := rfl
@[simp] lemma one_left : (1 : TwoAxis).left = 0 := rfl
@[simp] lemma one_right : (1 : TwoAxis).right = 0 := rfl
@[simp] lemma U_left : (U : TwoAxis).left = 1 := rfl
@[simp] lemma U_right : (U : TwoAxis).right = 1 := rfl

lemma pow_base_left (n : ℕ) : ((⟨1, 0⟩ : TwoAxis) ^ n) = ⟨n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

lemma pow_base_right (n : ℕ) : ((⟨0, 1⟩ : TwoAxis) ^ n) = ⟨0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

/-- 加权熵函数：`S t (a, b) = t * a + (1 − t) * b`，`t ∈ [0, 1]`。 -/
def weightedEntropyFunction (t : ℝ) (ht : t ∈ Set.Icc 0 1) : EntropyFunction TwoAxis where
  toFun := fun p => t * p.left + (1 - t) * p.right
  map_one' := by
    show t * (0 : ℕ) + (1 - t) * 0 = 0
    simp
  map_U' := by
    show t * (1 : ℕ) + (1 - t) * 1 = 1
    ring
  monotone' := fun a b h => by
    refine add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.1) ht.1)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.2) ?_)
    linarith [ht.2]
  map_mul' := fun x y => by
    rw [TwoAxis.mul_left, TwoAxis.mul_right]
    push_cast
    ring

/-- 熵函数完全分类（`spectrum.two-axis`，蓝图 §3）：两轴模型上的归一化可加单调函数
恰为加权熵函数族。 -/
theorem entropyFunction_classification (S : EntropyFunction TwoAxis) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : TwoAxis, S p = t * p.left + (1 - t) * p.right := by
  use S ⟨1, 0⟩
  constructor
  · constructor
    · have h01 : (1 : TwoAxis) ≤ ⟨1, 0⟩ := ⟨Nat.zero_le 1, Nat.le_refl 0⟩
      have := S.monotone' h01
      rwa [S.map_one'] at this
    · have h10 : (⟨1, 0⟩ : TwoAxis) ≤ (U : TwoAxis) := ⟨Nat.le_refl 1, Nat.zero_le 1⟩
      have := S.monotone' h10
      rwa [S.map_U'] at this
  · intro p
    have hsum : S (⟨0, 1⟩ : TwoAxis) = 1 - S ⟨1, 0⟩ := by
      have hmul : S ((⟨1, 0⟩ : TwoAxis) * ⟨0, 1⟩) = S ⟨1, 0⟩ + S ⟨0, 1⟩ := S.map_mul' _ _
      have hU : (⟨1, 0⟩ : TwoAxis) * ⟨0, 1⟩ = (U : TwoAxis) := rfl
      rw [hU, S.map_U'] at hmul
      linarith
    cases p with | mk a b =>
    have hdecomp : (⟨a, b⟩ : TwoAxis) = (⟨1, 0⟩ : TwoAxis) ^ a * (⟨0, 1⟩ : TwoAxis) ^ b := by
      rw [pow_base_left, pow_base_right]
      change ⟨a, b⟩ = TwoAxis.mul ⟨a, 0⟩ ⟨0, b⟩
      simp [TwoAxis.mul]
    rw [hdecomp, S.map_mul', S.map_pow, S.map_pow, hsum]
    simp only [TwoAxis.mul_left, TwoAxis.mul_right, pow_base_left, pow_base_right]
    push_cast
    ring

/-- `(2, 1)` 的谱是闭区间 `[1, 2]`。 -/
theorem spectrum_twoAxis_fst : Spectrum TwoAxis ⟨2, 1⟩ = Set.Icc 1 2 := by
  ext s
  rw [Spectrum, Set.mem_range]
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨t, ht, hf⟩ := entropyFunction_classification S
    have hval : (S : TwoAxis → ℝ) ⟨2, 1⟩ = 1 + t := by
      rw [hf]
      show t * (2 : ℕ) + (1 - t) * 1 = 1 + t
      push_cast
      ring
    rw [hval]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro hs
    obtain ⟨h1, h2⟩ := hs
    use weightedEntropyFunction (s - 1) ⟨by linarith, by linarith⟩
    show (s - 1) * (2 : ℕ) + (1 - (s - 1)) * 1 = s
    push_cast
    ring

/-- `(1, 2)` 的谱同样是闭区间 `[1, 2]`。 -/
theorem spectrum_twoAxis_snd : Spectrum TwoAxis ⟨1, 2⟩ = Set.Icc 1 2 := by
  ext s
  rw [Spectrum, Set.mem_range]
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨t, ht, hf⟩ := entropyFunction_classification S
    have hval : (S : TwoAxis → ℝ) ⟨1, 2⟩ = 2 - t := by
      rw [hf]
      show t * (1 : ℕ) + (1 - t) * 2 = 2 - t
      push_cast
      ring
    rw [hval]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro hs
    obtain ⟨h1, h2⟩ := hs
    use weightedEntropyFunction (2 - s) ⟨by linarith, by linarith⟩
    show (2 - s) * (1 : ℕ) + (1 - (2 - s)) * 2 = s
    push_cast
    ring

/-- 端点冲突（ACGN 第 2 讲）：两资源谱相同，但 `t = 0` 与 `t = 1` 处胜负相反。 -/
theorem weighted_endpoint_conflict :
    (weightedEntropyFunction 0 ⟨by norm_num, by norm_num⟩) ⟨2, 1⟩ <
      (weightedEntropyFunction 0 ⟨by norm_num, by norm_num⟩) ⟨1, 2⟩ ∧
    (weightedEntropyFunction 1 ⟨by norm_num, by norm_num⟩) ⟨2, 1⟩ >
      (weightedEntropyFunction 1 ⟨by norm_num, by norm_num⟩) ⟨1, 2⟩ := by
  constructor
  · show (0 : ℝ) * 2 + (1 - 0) * 1 < 0 * 1 + (1 - 0) * 2
    norm_num
  · show (1 : ℝ) * 2 + (1 - 1) * 1 > 1 * 1 + (1 - 1) * 2
    norm_num

/-- 谱相同不代表可比：两轴模型中 `(2, 1)` 与 `(1, 2)` 互不占优。 -/
theorem twoAxis_incomparable :
    ¬ (⟨2, 1⟩ : TwoAxis) ≤ ⟨1, 2⟩ ∧ ¬ (⟨1, 2⟩ : TwoAxis) ≤ ⟨2, 1⟩ := by
  constructor
  · intro h
    exact absurd h.1 (by norm_num)
  · intro h
    exact absurd h.2 (by norm_num)

end TwoAxis

/-- 空谱具体模型（蓝图 §3）：单点资源，`U ∥ U = U`，故不存在熵函数、任何谱为空。 -/
structure Collapsed

namespace Collapsed

instance : Monoid Collapsed where
  mul _ _ := ⟨⟩
  one := ⟨⟩
  mul_assoc := by
    intro a b c
    cases a; cases b; cases c
    rfl
  one_mul := by
    intro a
    cases a
    rfl
  mul_one := by
    intro a
    cases a
    rfl

instance : Preorder Collapsed where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

instance : ResourceTheory Collapsed where
  U := ⟨⟩
  mul_le_mul_left' _ _ _ _ := trivial

instance : CommResourceTheory Collapsed where
  mul_comm _ _ := rfl

theorem U_sq_le : (U : Collapsed) * U ≤ U := ⟨⟩

theorem spectrum_empty : Spectrum Collapsed ⟨⟩ = ∅ :=
  spectrum_empty_of_U_sq_le U_sq_le ⟨⟩

end Collapsed

end ACG
