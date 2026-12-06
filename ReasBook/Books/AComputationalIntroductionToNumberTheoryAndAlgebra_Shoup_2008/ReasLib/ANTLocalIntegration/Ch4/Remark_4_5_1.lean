/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SumTwoSquares
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_10_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_5_4

/-!
# Remark 4.5.1 (source §4.5): Fermat's two squares theorem is made effective

Source passage (Shoup, §4.5, opening paragraph):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 104.




The remark asserts no new mathematics beyond a recall and an announcement. The recalled
existence statement is owned by the project theorem
`Ch2.Theorem_2_10_4.prime_eq_sq_add_sq_iff_modFourEqOne` (source Theorem 2.34) and its canonical
mathlib witness layer `Nat.Prime.sq_add_sq`; the announced effective procedure, together with the
explicit output data `r, t` and its correctness identity `r² + t² = p`, is owned by the bundled
`Int.TwoSquaresAlgorithm` of `Ch4.Exercise_4_5_4`. The declarations below only cite those owners
and restate the remark's integer-witness wording as a thin bridge.

This file carries statements only: every proof body is `:= sorry`.
-/

public section

/- Remark 4.5.1: canonical owners cited by the remark. `Nat.Prime.sq_add_sq` is the mathlib
existence theorem for primes `p` with `p % 4 ≠ 3`; `Ch2.Theorem_2_10_4` is the source Theorem 2.34
in integer-witness form with congruence `(p : ℤ) ≡ 1 [ZMOD 4]`; `Int.TwoSquaresAlgorithm`
bundles the announced effective algorithm, whose correctness is
`Int.TwoSquaresAlgorithm.algorithm_correct` (`r² + t² = p` for the explicit read-off values).
The remark recalls Theorem 2.34 and announces the effective §4.5 algorithm. -/
#check @Nat.Prime.sq_add_sq
#check @Ch2.Theorem_2_10_4.prime_eq_sq_add_sq_iff_modFourEqOne
#check @Int.TwoSquaresAlgorithm
#check @Int.TwoSquaresAlgorithm.algorithm_correct
#check @Int.TwoSquaresAlgorithm.exists_sq_add_sq

namespace Ch4.Remark_4_5_1

/-- Remark 4.5.1: every prime `p` with `p ≡ 1 (mod 4)` is a sum of two integer squares, in the
literal integer-witness form announced by the remark, `p = r² + t²` with `r, t : ℤ`. -/
theorem prime_exists_sq_add_sq_mod_eq_one (p : ℕ) (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    ∃ r t : ℤ, (p : ℤ) = r ^ 2 + t ^ 2 :=
  sorry

end Ch4.Remark_4_5_1

end
