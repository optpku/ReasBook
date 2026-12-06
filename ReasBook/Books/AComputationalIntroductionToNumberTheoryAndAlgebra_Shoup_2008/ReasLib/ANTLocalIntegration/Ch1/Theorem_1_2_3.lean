/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Int.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_5

/-!
# Theorem 1.2.3: `a*s + b*t = r` is solvable if and only if `gcd(a, b) ∣ r`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 25.




The greatest common divisor is the canonical value `Int.gcd a b : ℕ`, viewed in `ℤ`. The predicate
"relatively prime" is the canonical mathlib owner `IsCoprime`, tied to `Int.gcd a b = 1` by
`Int.isCoprime_iff_gcd_eq_one'` of Definition 1.2.5. The general solvability statement is the
`ℤ`-valued form of the ideal identity `aℤ + bℤ = gcd(a, b)ℤ` (Theorem 1.2.2) and of mathlib's
`Int.gcd_dvd_iff`; both clauses are stated atomically below.
-/

public section

namespace Int

/-- Theorem 1.2.3 (1): for all integers `a`, `b`, `r`, the equation `a * s + b * t = r` has a
solution in integers `s`, `t` if and only if `gcd(a, b)` divides `r`. Source numbering:
Theorem 1.8. -/
theorem exists_eq_mul_add_mul_iff_gcd_dvd (a b r : ℤ) :
    (∃ s t : ℤ, a * s + b * t = r) ↔ ((Int.gcd a b : ℤ) ∣ r) :=
  by
    constructor
    · rintro ⟨s, t, rfl⟩
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b))
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b))
    · rintro ⟨k, rfl⟩
      refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
      simp only [Int.gcd_eq_gcd_ab, add_mul, mul_assoc]

/-- Theorem 1.2.3 (2): the integers `a` and `b` are relatively prime, `IsCoprime a b`, if and only
if there exist integers `s` and `t` with `a * s + b * t = 1`. This is the "in particular" clause of
the source (Theorem 1.8), i.e. the case `r = 1` of clause (1). -/
theorem isCoprime_iff_exists_eq_mul_add_mul (a b : ℤ) :
    IsCoprime a b ↔ ∃ s t : ℤ, a * s + b * t = 1 :=
  by
    simpa only [IsCoprime, mul_comm]

/-- The divisibility side of Theorem 1.2.3 (1) in the orientation produced by mathlib's
`Int.gcd_dvd_iff`: `gcd(a, b) ∣ r` holds exactly when `r` is a combination `a * s + b * t`. -/
theorem gcd_dvd_iff_exists_eq_mul_add_mul (a b r : ℤ) :
    ((Int.gcd a b : ℤ) ∣ r) ↔ ∃ s t : ℤ, a * s + b * t = r :=
  by
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
      simp only [Int.gcd_eq_gcd_ab, add_mul, mul_assoc]
    · rintro ⟨s, t, rfl⟩
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b))
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b))

/-- The constructive companion of Theorem 1.2.3 (1): the greatest common divisor of `a` and `b`
is itself an integer combination `a * s + b * t`, namely with the Bézout coefficients
`Int.gcdA a b` and `Int.gcdB a b`. -/
theorem gcd_eq_mul_gcdA_add_mul_gcdB (a b : ℤ) :
    (Int.gcd a b : ℤ) = a * Int.gcdA a b + b * Int.gcdB a b :=
  by
    exact Int.gcd_eq_gcd_ab a b

end Int

end
