/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_4
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch1.Definition_1_2_4

/-!
# Theorem 1.2.2: greatest common divisors and the ideal `aℤ + bℤ`

The source theorem (numbered Theorem 1.7 in the text) states: for all `a, b : ℤ` there exists a
unique greatest common divisor `d` of `a` and `b`, and moreover `aℤ + bℤ = dℤ`.

The greatest common divisor is the normalized (`0 ≤ d`) predicate owner
`Int.IsGreatestCommonDivisor` of Definition 1.2.4; the ideal `aℤ + bℤ` is the bundled ideal
`Ideal.span ({a, b} : Set ℤ)` and `dℤ` is `Ideal.span ({d} : Set ℤ)`. The canonical value owner
`Int.gcd a b` supplies the witness, and `EuclideanDomain.span_gcd` supplies the ideal identity.
-/

public section

namespace Int

/-- Theorem 1.2.2: for all integers `a` and `b` there is a unique greatest common divisor `d`, and
the ideal `aℤ + bℤ` equals `dℤ`. Source numbering: Theorem 1.7. -/
theorem existsUnique_isGreatestCommonDivisor_span_pair (a b : ℤ) :
    ∃! d : ℤ, IsGreatestCommonDivisor d a b ∧
      Ideal.span ({a, b} : Set ℤ) = Ideal.span ({d} : Set ℤ) :=
  by
    have hab : (Int.gcd a b : ℤ) ∣ a ∧ (Int.gcd a b : ℤ) ∣ b :=
      ⟨Int.gcd_dvd_left a b, Int.gcd_dvd_right a b⟩
    have hnon : 0 ≤ (Int.gcd a b : ℤ) := Int.natCast_nonneg _
    have hspan : Ideal.span ({a, b} : Set ℤ) = Ideal.span ({(Int.gcd a b : ℤ)} : Set ℤ) := by
      rw [Int.coe_gcd]
      exact (_root_.span_gcd a b).symm
    refine ⟨(Int.gcd a b : ℤ), ⟨⟨hnon, hab, ?_⟩, hspan⟩, ?_⟩
    · intro e he
      exact Int.dvd_coe_gcd he.1 he.2
    · intro d hd
      obtain ⟨⟨hn, ha, hmax⟩, _⟩ := hd
      exact Int.dvd_antisymm hn hnon (Int.dvd_coe_gcd ha.1 ha.2) (hmax _ hab)

/-- Theorem 1.2.2, existence clause: there is a greatest common divisor `d` of `a` and `b` with
`aℤ + bℤ = dℤ`. -/
theorem exists_isGreatestCommonDivisor (a b : ℤ) :
    ∃ d : ℤ, IsGreatestCommonDivisor d a b ∧
      Ideal.span ({a, b} : Set ℤ) = Ideal.span ({d} : Set ℤ) :=
  (existsUnique_isGreatestCommonDivisor_span_pair a b).exists

/-- Theorem 1.2.2 at the canonical value owner: `aℤ + bℤ = (Int.gcd a b)ℤ`. -/
theorem span_pair_eq_span_gcd (a b : ℤ) :
    Ideal.span ({a, b} : Set ℤ) = Ideal.span ({(Int.gcd a b : ℤ)} : Set ℤ) :=
  by
    rw [Int.coe_gcd]
    exact (_root_.span_gcd a b).symm

end Int

end
