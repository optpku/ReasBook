/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.ArithmeticAsymptotics
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The actual one-variable Euler coefficient in source Lemma 3.2.
Zero is totalized to zero, while positive inputs are exactly
1_(gcd(n,l)=1) muStar(n) phi(n) / n^3. -/
namespace Paper.OneVariableEuler

noncomputable def muStarReal : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun _ ↦ (-1 : ℝ)

theorem muStarReal_isMultiplicative : ArithmeticFunction.IsMultiplicative muStarReal :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem muStarReal_eq {n : ℕ} (hn : n ≠ 0) : muStarReal n = Paper.muStar n := by
  simp [muStarReal, ArithmeticFunction.prodPrimeFactors_apply hn, Finset.prod_const, Paper.muStar]

theorem norm_muStarReal {n : ℕ} (hn : n ≠ 0) : ‖muStarReal n‖ = 1 := by
  simp [muStarReal, ArithmeticFunction.prodPrimeFactors_apply hn, Finset.prod_const]

/-- The source coprime-filtered Dirichlet coefficient, including its zero value. -/
noncomputable def coefficient (l : ℕ) : ArithmeticFunction ℝ where
  toFun n := if Nat.Coprime n l then muStarReal n * (Nat.totient n : ℝ) / (n : ℝ)^3 else 0
  map_zero' := by simp

@[simp] theorem coefficient_apply (l n : ℕ) :
    coefficient l n =
      if Nat.Coprime n l then muStarReal n * (Nat.totient n : ℝ) / (n : ℝ)^3 else 0 := rfl

/-- Exact comparison with the paper's muStar on all positive arguments. -/
theorem coefficient_source {l n : ℕ} (hn : 0 < n) :
    coefficient l n =
      if Nat.Coprime n l then Paper.muStar n * Paper.phi n / (n : ℝ)^3 else 0 := by
  simp only [coefficient_apply, muStarReal_eq hn.ne', Paper.phi]

theorem coefficient_isMultiplicative (l : ℕ) :
    ArithmeticFunction.IsMultiplicative (coefficient l) := by
  refine ⟨?_, ?_⟩
  · simp [coefficient_apply, muStarReal_isMultiplicative.map_one]
  · intro a b hab
    by_cases ha : Nat.Coprime a l <;> by_cases hb : Nat.Coprime b l
    · simp only [coefficient_apply]
      rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb,
        muStarReal_isMultiplicative.map_mul_of_coprime hab, Nat.totient_mul hab]
      simp only [Nat.cast_mul, mul_pow]
      rw [div_mul_div_comm]
      congr 1
      ring
    · simp [coefficient_apply, Nat.coprime_mul_iff_left, hb]
    · simp [coefficient_apply, Nat.coprime_mul_iff_left, ha]
    · simp [coefficient_apply, Nat.coprime_mul_iff_left, ha]

/-- Uniform absolute comparison by the convergent p-series of exponent2. -/
theorem norm_coefficient_le (l n : ℕ) : ‖coefficient l n‖ ≤ 1 / (n : ℝ)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hc : Nat.Coprime n l
  · have hnorm : ‖coefficient l n‖ = (Nat.totient n : ℝ) / (n : ℝ)^3 := by
      simp only [coefficient_apply, if_pos hc, norm_div, norm_mul, norm_muStarReal hn,
        one_mul, norm_pow, Real.norm_natCast]
    rw [hnorm]
    have hphi : (Nat.totient n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.totient_le n)
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc
      (Nat.totient n : ℝ) / (n : ℝ)^3 ≤ (n : ℝ) / (n : ℝ)^3 :=
        div_le_div_of_nonneg_right hphi (pow_nonneg hnpos.le _)
      _ = 1 / (n : ℝ)^2 := by field_simp
  · simp only [coefficient_apply, if_neg hc, norm_zero]
    positivity

theorem coefficient_abs_summable (l : ℕ) : Summable (fun n ↦ ‖coefficient l n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_coefficient_le l)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))

/-- This Euler-product bridge has its multiplicativity and absolute-convergence
hypotheses proved above, rather than supplied as unproved main assumptions. -/
theorem coefficient_euler_product (l : ℕ) :
    ∏' p : Nat.Primes, ∑' k : ℕ, coefficient l (p.val ^ k) = ∑' n : ℕ, coefficient l n :=
  (coefficient_isMultiplicative l).eulerProduct_tprod (coefficient_abs_summable l)

/-- The source muStar is -1 on every positive prime power. -/
theorem muStarReal_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    muStarReal (p^k) = -1 := by
  simp [muStarReal, ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_prime_pow hk.ne' hp]

/-- Explicit prime-power value, with the p|l branch retained. -/
theorem coefficient_prime_pow_succ (l p k : ℕ) (hp : p.Prime) :
    coefficient l (p^(k+1)) =
      if Nat.Coprime p l then
        -((p : ℝ)^k * ((p : ℝ)-1)) / ((p : ℝ)^(k+1))^3 else 0 := by
  simp only [coefficient_apply, Nat.coprime_pow_left_iff (Nat.succ_pos k),
    muStarReal_prime_pow hp (Nat.succ_pos k), Nat.totient_prime_pow_succ hp k]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one, neg_one_mul]

end Paper.OneVariableEuler
