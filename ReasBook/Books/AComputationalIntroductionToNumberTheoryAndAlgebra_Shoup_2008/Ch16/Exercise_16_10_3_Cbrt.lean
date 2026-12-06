/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Real cube root

Mathlib does not provide a real cube root, so this module defines the concrete real cube root
`realCbrt x = x ^ (1/3 : ℝ)` together with its basic value and integrality lemmas. These are
primitive real-analysis facts reused by the degree computations for `Real.sqrt 2` and `realCbrt 2`.
-/

@[expose] public section

open Polynomial

namespace Ch16.Exercise_16_10_3

/-- The real cube root of a nonnegative real number: `realCbrt x = x ^ (1/3 : ℝ)`. -/
noncomputable def realCbrt (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 3)

/-- `realCbrt` is nonnegative on nonnegative arguments. -/
theorem realCbrt_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realCbrt x :=
  Real.rpow_nonneg hx _

/-- Cubing the real cube root recovers the original nonnegative number. -/
theorem realCbrt_cube {x : ℝ} (hx : 0 ≤ x) : realCbrt x ^ 3 = x := by
  rw [show realCbrt x ^ 3 = (x ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) from by
    unfold realCbrt
    exact (Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 3).symm]
  rw [← Real.rpow_mul hx (1 / 3) 3, show ((1 : ℝ) / 3 * 3) = 1 by norm_num, Real.rpow_one]

/-- The real cube root of `2` is positive. -/
theorem realCbrt_two_pos : 0 < realCbrt 2 :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- The real cube root of `2` is a root of `X ^ 3 - 2`. -/
theorem realCbrt_two_cube : realCbrt 2 ^ 3 = 2 :=
  realCbrt_cube (by norm_num)

private theorem irrational_of_pow_eq_two {x : ℝ} {n : ℕ} (hn : 1 < n)
    (h : x ^ n = 2) : Irrational x := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply irrational_nrt_of_n_not_dvd_multiplicity n (m := 2) (by norm_num) 2 (by exact_mod_cast h)
  change multiplicity (2 : ℤ) (2 : ℤ) % n ≠ 0
  rw [multiplicity_self, Nat.mod_eq_of_lt hn]
  decide

private theorem X_pow_sub_two_irreducible {n : ℕ} (hn : n.Prime) :
    Irreducible (X ^ n - C (2 : ℚ)) := by
  apply X_pow_sub_C_irreducible_of_prime hn
  intro x hx
  have irrational := irrational_of_pow_eq_two hn.one_lt (x := (x : ℝ)) (by exact_mod_cast hx)
  exact irrational.ne_rat x rfl

/-- `realCbrt 2` is irrational. -/
theorem irrational_realCbrt_two : Irrational (realCbrt 2) :=
  irrational_of_pow_eq_two (by decide) realCbrt_two_cube

/-- `realCbrt 2` is not rational. -/
theorem realCbrt_two_not_mem_range_rat : realCbrt 2 ∉ Set.range (fun q : ℚ => (q : ℝ)) :=
  irrational_realCbrt_two

/-- `realCbrt 2` is integral over `ℚ`. -/
theorem isIntegral_realCbrt_two : IsIntegral ℚ (realCbrt 2) :=
  ⟨X ^ 3 - C 2, monic_X_pow_sub_C 2 (by norm_num), by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, realCbrt_two_cube]
    norm_num⟩

/-- `Real.sqrt 2` is integral over `ℚ`. -/
theorem isIntegral_sqrt_two : IsIntegral ℚ (Real.sqrt 2) :=
  ⟨X ^ 2 - C 2, monic_X_pow_sub_C 2 (by norm_num), by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num⟩

/-- `Real.sqrt 2 + realCbrt 2` is integral over `ℚ`. -/
theorem isIntegral_sqrt_two_add_realCbrt_two : IsIntegral ℚ (Real.sqrt 2 + realCbrt 2) :=
  isIntegral_sqrt_two.add isIntegral_realCbrt_two

/-- The minimal polynomial of `Real.sqrt 2` over `ℚ` is `X ^ 2 - 2`. -/
theorem minpoly_sqrt_two : minpoly ℚ (Real.sqrt 2) = X ^ 2 - C 2 :=
  by
  symm
  refine minpoly.eq_of_irreducible_of_monic (X_pow_sub_two_irreducible Nat.prime_two) ?_
    (monic_X_pow_sub_C 2 (by decide))
  rw [map_sub, map_pow, aeval_X, aeval_C, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The minimal polynomial of `realCbrt 2` over `ℚ` is `X ^ 3 - 2`. -/
theorem minpoly_realCbrt_two : minpoly ℚ (realCbrt 2) = X ^ 3 - C 2 :=
  by
  symm
  refine minpoly.eq_of_irreducible_of_monic (X_pow_sub_two_irreducible Nat.prime_three) ?_
    (monic_X_pow_sub_C 2 (by decide))
  rw [map_sub, map_pow, aeval_X, aeval_C, realCbrt_two_cube]
  norm_num

end Ch16.Exercise_16_10_3
