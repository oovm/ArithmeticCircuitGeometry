import Mathlib

open Polynomial

namespace ACG
namespace Applications

/-- 辅助多项式 `W = A'B - AB'`（蓝图 §5）：三种写法 `A'B - AB'`、`A'C - AC'`、
`BC' - B'C` 由 `A + B = C` 互推，正特征下须逐例检查 `W ≠ 0`。 -/
noncomputable def masonW {K : Type*} [Field K] (A B : K[X]) : K[X] :=
  A.derivative * B - A * B.derivative

/-- 次数上界（Mason–Stothers 右半边）：非常数 `A, B` 时 `deg W ≤ deg A + deg B - 1`。
导数次数引理 `natDegree_derivative_le` 在正特征下同样成立（零导数走截断减），
因此不需要可分性假设；`W = 0` 时左边按空多项式约定为 `0`，不等式仍真。 -/
theorem masonW_natDegree_bound {K : Type*} [Field K] (A B : K[X])
    (ha : 1 ≤ A.natDegree) (hb : 1 ≤ B.natDegree) :
    (masonW A B).natDegree ≤ A.natDegree + B.natDegree - 1 := by
  have h1 : (A.derivative * B).natDegree ≤ (A.natDegree - 1) + B.natDegree :=
    (natDegree_mul_le (p := A.derivative) (q := B)).trans
      (Nat.add_le_add_right (natDegree_derivative_le A) B.natDegree)
  have h2 : (A * B.derivative).natDegree ≤ A.natDegree + (B.natDegree - 1) :=
    (natDegree_mul_le (p := A) (q := B.derivative)).trans
      (Nat.add_le_add_left (natDegree_derivative_le B) A.natDegree)
  show (A.derivative * B - A * B.derivative).natDegree ≤ _
  refine (natDegree_sub_le (p := A.derivative * B) (q := A * B.derivative)).trans ?_
  refine max_le ?_ ?_
  · exact h1.trans (by omega)
  · exact h2.trans (by omega)

/-- 三种写法之一：`W(A, A+B) = W(A, B)`，即 `W = A'C - AC'`（`C = A + B`）。
重标为最大次数者的约定在应用时另行处理，这里只登记代数恒等式。 -/
theorem masonW_alt {K : Type*} [Field K] (A B : K[X]) :
    masonW A (A + B) = masonW A B := by
  unfold masonW
  rw [Polynomial.derivative_add]
  ring

/-- 幂降一仍整除：`P^(E-1) ∣ P^E`，`E = 0` 时右边为 `1`。 -/
theorem pow_sub_one_dvd_pow {R : Type*} [CommMonoid R] (P : R) (E : ℕ) :
    P ^ (E - 1) ∣ P ^ E := by
  rcases E with _| n
  · exact dvd_refl _
  · rw [Nat.succ_sub_one]
    exact ⟨P, pow_succ P n⟩

/-- 局部重数核心（M2 验收"局部重数与次数之间的关系"）：`P^E ∣ A` 时 `P^(E-1) ∣ A'`。
证明只用 `A = P^E · R` 的乘积求导：`(P^E)' = E • P^(E-1) · P'`，
正特征下 `E • P'` 整体系数消失也无妨——消失项仍被 `P^(E-1)` 整除。 -/
theorem pow_sub_one_dvd_derivative {K : Type*} [Field K] (P A : K[X]) (E : ℕ)
    (hE : P ^ E ∣ A) : P ^ (E - 1) ∣ A.derivative := by
  obtain ⟨R, rfl⟩ := hE
  rcases E with _| n
  · simp
  · rw [Nat.succ_sub_one, derivative_mul, derivative_pow]
    refine dvd_add (dvd_mul_of_dvd_left ?_ R) (dvd_mul_of_dvd_left ?_ _)
    · exact ⟨(n + 1 : ℕ) • P.derivative,
        by simp [nsmul_eq_mul, mul_assoc, mul_comm]⟩
    · exact pow_dvd_pow P (Nat.le_succ n)

/-- 左因子局部引理：`P^E ∣ A` 时 `P^(E-1) ∣ W(A, B)`——两项 `A'B` 与 `AB'`
都被 `P^(E-1)` 整除。 -/
theorem pow_sub_one_dvd_masonW_of_dvd_left {K : Type*} [Field K] (A B P : K[X]) (E : ℕ)
    (hE : P ^ E ∣ A) : P ^ (E - 1) ∣ masonW A B := by
  show P ^ (E - 1) ∣ A.derivative * B - A * B.derivative
  refine dvd_sub ((pow_sub_one_dvd_derivative P A E hE).mul_right B)
    ((dvd_trans (pow_sub_one_dvd_pow P E) hE).mul_right B.derivative)

/-- 右因子局部引理：`P^E ∣ B` 时 `P^(E-1) ∣ W(A, B)`。 -/
theorem pow_sub_one_dvd_masonW_of_dvd_right {K : Type*} [Field K] (A B P : K[X]) (E : ℕ)
    (hE : P ^ E ∣ B) : P ^ (E - 1) ∣ masonW A B := by
  show P ^ (E - 1) ∣ A.derivative * B - A * B.derivative
  refine dvd_sub ((dvd_trans (pow_sub_one_dvd_pow P E) hE).mul_left A.derivative)
    ((pow_sub_one_dvd_derivative P B E hE).mul_left A)

/-- 和因子局部引理：`P^E ∣ A + B` 时 `P^(E-1) ∣ W(A, B)`，经 `W(A, A+B) = W(A, B)`。 -/
theorem pow_sub_one_dvd_masonW_of_dvd_sum {K : Type*} [Field K] (A B P : K[X]) (E : ℕ)
    (hE : P ^ E ∣ A + B) : P ^ (E - 1) ∣ masonW A B := by
  have h := pow_sub_one_dvd_masonW_of_dvd_right A (A + B) P E hE
  rw [masonW_alt] at h
  exact h

/-- 不可约因子三分：`P` 整除 `A · B · (A+B)` 时落在某个因子上。 -/
theorem mason_factor_cases {K : Type*} [Field K] {P A B : K[X]}
    (hPI : Irreducible P) (hpd : P ∣ A * B * (A + B)) :
    P ∣ A ∨ P ∣ B ∨ P ∣ A + B := by
  have hp := hPI.prime
  rcases hp.dvd_mul.mp hpd with hPAB | hPC
  · rcases hp.dvd_mul.mp hPAB with hPA | hPB
    · exact Or.inl hPA
    · exact Or.inr (Or.inl hPB)
  · exact Or.inr (Or.inr hPC)

/-- 互素排斥：`P` 不可约、`P ∣ A` 且 `A, B` 互素时 `P ∤ B`。 -/
theorem not_dvd_of_coprime {K : Type*} [Field K] {P A B : K[X]}
    (hPI : Irreducible P) (hAB : IsCoprime A B) (hPA : P ∣ A) : ¬P ∣ B := by
  intro hPB
  obtain ⟨x, y, hxy⟩ := hAB
  have h1 : P ∣ 1 := by
    rw [← hxy]
    exact dvd_add (hPA.mul_left x) (hPB.mul_left y)
  exact hPI.1 (isUnit_of_dvd_one h1)

/-- 素元互素判据：`P` 素、`P ∤ Q` 时 `P^E` 与 `Q` 互素。 -/
theorem isCoprime_pow_of_not_dvd {K : Type*} [Field K] {P Q : K[X]}
    (hp : Prime P) (hPQ : ¬P ∣ Q) (E : ℕ) : IsCoprime (P ^ E) Q :=
  ((hp.coprime_iff_not_dvd).mpr hPQ).pow_left (m := E)

set_option maxHeartbeats 1000000 in
/-- Mason–Stothers 左半（局部重数与次数，M2 验收）：`A + B = C` 两两互素、
`W ≠ 0` 时，对 `ABC` 的任一有限首一不可约因子族 `S`（`P^(e P) ∣ ABC`、
`e P ≥ 1`、族内两两互素），重数亏损和受 `deg W` 控制：

`Σ (e P - 1) · deg P ≤ deg W`。

取 `S` 为 `ABC` 的全部首一不可约因子即得 `deg(ABC) - deg rad(ABC) ≤ deg W`；
`rad` 的 `factorization` 实例化列为后续命题。 -/
theorem mason_multiplicity_bound {K : Type*} [Field K] (A B : K[X])
    (hW : masonW A B ≠ 0) (S : Finset (K[X])) (e : K[X] → ℕ)
    (hS : ∀ P ∈ S, Irreducible P ∧ P.Monic ∧ 1 ≤ e P ∧ P ^ e P ∣ A * B * (A + B))
    (hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q)
    (hAB : IsCoprime A B) (hBC : IsCoprime B (A + B)) (hCA : IsCoprime (A + B) A) :
    ∑ P ∈ S, (e P - 1) * P.natDegree ≤ (masonW A B).natDegree := by
  have hlocal : ∀ P ∈ S, P ^ (e P - 1) ∣ masonW A B := by
    intro P hP
    obtain ⟨hPI, hpm, he1, hdvd⟩ := hS P hP
    have hp := hPI.prime
    have hpd : P ∣ A * B * (A + B) := by
      simpa using (pow_dvd_pow (a := P) he1).trans hdvd
    rcases mason_factor_cases hPI hpd with hPA | hPB | hPC
    · -- `P ∣ A`：两两互素把 `P^e` 全部逼进 `A`。
      have hnB : ¬P ∣ B := not_dvd_of_coprime hPI hAB hPA
      have hnC : ¬P ∣ A + B := not_dvd_of_coprime hPI hCA.symm hPA
      have hc : IsCoprime (P ^ e P) (B * (A + B)) :=
        (isCoprime_pow_of_not_dvd hp hnB (e P)).mul_right
          (isCoprime_pow_of_not_dvd hp hnC (e P))
      have hpe : P ^ e P ∣ A := by
        have h : A * B * (A + B) = B * (A + B) * A := by ring
        rw [h] at hdvd
        exact hc.dvd_of_dvd_mul_left hdvd
      exact pow_sub_one_dvd_masonW_of_dvd_left A B P (e P) hpe
    · -- `P ∣ B`：同理逼进 `B`。
      have hnA : ¬P ∣ A := not_dvd_of_coprime hPI hAB.symm hPB
      have hnC : ¬P ∣ A + B := not_dvd_of_coprime hPI hBC hPB
      have hc : IsCoprime (P ^ e P) (A * (A + B)) :=
        (isCoprime_pow_of_not_dvd hp hnA (e P)).mul_right
          (isCoprime_pow_of_not_dvd hp hnC (e P))
      have hpe : P ^ e P ∣ B := by
        have h : A * B * (A + B) = A * (A + B) * B := by ring
        rw [h] at hdvd
        exact hc.dvd_of_dvd_mul_left hdvd
      exact pow_sub_one_dvd_masonW_of_dvd_right A B P (e P) hpe
    · -- `P ∣ A + B`：同理逼进 `A + B`，经 `masonW_alt` 回到 `W(A, B)`。
      have hnA : ¬P ∣ A := not_dvd_of_coprime hPI hCA hPC
      have hnB : ¬P ∣ B := not_dvd_of_coprime hPI hBC.symm hPC
      have hc : IsCoprime (P ^ e P) (A * B) :=
        (isCoprime_pow_of_not_dvd hp hnA (e P)).mul_right
          (isCoprime_pow_of_not_dvd hp hnB (e P))
      have hpe : P ^ e P ∣ A + B := hc.dvd_of_dvd_mul_left hdvd
      exact pow_sub_one_dvd_masonW_of_dvd_sum A B P (e P) hpe
  have hpair : (↑S : Set (K[X])).Pairwise (Function.onFun IsCoprime fun P => P ^ (e P - 1)) := by
    intro P hP Q hQ hne
    exact (hcop P hP Q hQ hne).pow (m := e P - 1) (n := e Q - 1)
  have hprod : ∏ P ∈ S, P ^ (e P - 1) ∣ masonW A B :=
    Finset.prod_dvd_of_coprime hpair hlocal
  obtain ⟨c, hc⟩ := hprod
  have hne0 : (∏ P ∈ S, P ^ (e P - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P hP => Monic.ne_zero ((hS P hP).2.1.pow _)
  have hc0 : c ≠ 0 := by
    intro h
    exact hW (hc.trans (by rw [h, mul_zero]))
  have hdeg : (∏ P ∈ S, P ^ (e P - 1)).natDegree ≤ (masonW A B).natDegree := by
    rw [hc, natDegree_mul hne0 hc0]
    exact Nat.le_add_right _ _
  calc ∑ P ∈ S, (e P - 1) * P.natDegree
      _ = ∑ P ∈ S, (P ^ (e P - 1)).natDegree := by
        refine Finset.sum_congr rfl (fun P hP => ?_)
        exact ((hS P hP).2.1.natDegree_pow (e P - 1)).symm
      _ = (∏ P ∈ S, P ^ (e P - 1)).natDegree := by
        rw [← natDegree_prod_of_monic S (fun P => P ^ (e P - 1))
          (fun P hP => (hS P hP).2.1.pow _)]
      _ ≤ (masonW A B).natDegree := hdeg

end Applications
end ACG
