/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_2_17_CoprimeDenominators

/-!
# Example 7.2.17: rationals with denominator coprime to `m`

Shoup, Example 7.26: for a positive integer `m`, the set `ℚ⁽ᵐ⁾` of rationals writable as `a / b`
with `b` relatively prime to `m` is a subring of `ℚ`, and its units are exactly the rationals
`a / b` with `gcd(a, m) = gcd(b, m) = 1`.

The subring is realized as the `ℤ`-subalgebra `coprimeDenSubalgebra m` (the localization of `ℤ` at
the powers of `m` inside `ℚ`), with the `Subring ℚ` view `coprimeDenSubring m`. The defining
`gcd`-condition appears in `mem_coprimeDenSubalgebra_iff_gcd`; closure under `+` and `·` is
supplied by the `Subring`/`Subalgebra` structure itself, and the unit criterion appears in
`isUnit_iff_num_den_coprime_m` and `isUnit_iff_isCoprime`.
-/

public section

namespace Ch7

/-- Example 7.2.17 (1): the source's set `ℚ⁽ᵐ⁾` of rationals `a / b` with `b` relatively prime to
`m` is the subring `coprimeDenSubring m` of `ℚ`, the `ℤ`-subalgebra `coprimeDenSubalgebra m` (the
localization of `ℤ` at the powers of `m`) viewed as a subring. -/
theorem example_7_2_17_subring (m : ℕ) (q : ℚ) :
    q ∈ coprimeDenSubring m ↔
      ∃ a b : ℤ, b ≠ 0 ∧ Int.gcd b (m : ℤ) = 1 ∧ q = (a : ℚ) / (b : ℚ) :=
  sorry

/-- Example 7.2.17 (2): if `m > 0`, `q ∈ ℚ⁽ᵐ⁾`, and `q = a / b` is written with `gcd(a, b) = 1`,
then `q` is a unit of `ℚ⁽ᵐ⁾` if and only if `gcd(a, m) = gcd(b, m) = 1`. -/
theorem example_7_2_17_isUnit (m : ℕ) (hm : 0 < m) (a b : ℤ) (hb : b ≠ 0)
    (hq : (a : ℚ) / (b : ℚ) ∈ coprimeDenSubalgebra m) (hab : IsCoprime a b) :
    IsUnit (⟨(a : ℚ) / (b : ℚ), hq⟩ : coprimeDenSubalgebra m) ↔
      IsCoprime a (m : ℤ) ∧ IsCoprime b (m : ℤ) :=
  sorry

theorem example_7_2_17_isUnit_iff_representation (m : ℕ) (hm : 0 < m)
    (q : coprimeDenSubalgebra m) :
    IsUnit q ↔ ∃ a b : ℤ, b ≠ 0 ∧
      Int.gcd a (m : ℤ) = 1 ∧ Int.gcd b (m : ℤ) = 1 ∧
      (q : ℚ) = (a : ℚ) / (b : ℚ) := by
  sorry

end Ch7

end
