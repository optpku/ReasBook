/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- Exactly printed Conjecture5.22, retained as a hypothesis rather than silently asserted. -/
def SourceArithmeticProgressionConjecture : Prop :=
  ∀ (x : ℝ) (d a : ℕ), 2 ≤ x → 2 ≤ d → a.Coprime d →
    |(Nat.primesInAP x d a : ℝ) - Nat.logarithmicIntegral x / (d.totient : ℝ)| ≤
      Real.sqrt x * (Real.log x + 2 * Real.log d)

def sourceBitPrimes (ell : ℕ) : Finset ℕ :=
  (Finset.Icc (2^(ell-1)) (2^ell-1)).filter Nat.Prime

def sourceSmallSquarefreePart (p y : ℕ) : ℕ := (sourceSmallPrimes p y).prod id

/-- This finite sum/cardinality quotient is precisely the expectation under the uniform ell-bit-prime law. -/
def sourceExpectedLogSmallPart (ell y : ℕ) : ℝ :=
  (∑ p ∈ sourceBitPrimes ell, Real.log (sourceSmallSquarefreePart p y)) / (sourceBitPrimes ell).card

/-- The recovered missing tail of printed Exercise11.14 is log y+O(1), uniformly for positive integer cutoffs. -/
theorem expected_log_small_prime_part (h : SourceArithmeticProgressionConjecture) :
    (∀ p y : ℕ, p.Prime → sourceSmallSquarefreePart p y ∣ sourceSmallPrimePowerPart p y) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ell : ℕ in atTop, ∀ y : ℕ,
      1 ≤ y → (y : ℝ) ≤ (2 : ℝ)^((ell : ℝ)/3) →
      |sourceExpectedLogSmallPart ell y - Real.log y| ≤ C := by sorry

/-- Real cutoffs use their exact integer-prime cutoff. Below1 the finite product is1;
for each fixed positive real cutoff the extra -log y is an O(1) constant. -/
def sourceExpectedLogSmallPartReal (ell : ℕ) (y : ℝ) : ℝ := sourceExpectedLogSmallPart ell ⌊y⌋₊

theorem expected_log_small_prime_part_real (h : SourceArithmeticProgressionConjecture) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ell : ℕ in atTop, ∀ y : ℝ,
      0 < y → y ≤ (2 : ℝ)^((ell : ℝ)/3) →
      |sourceExpectedLogSmallPartReal ell y - Real.log y| ≤ C + max 0 (-Real.log y) := by sorry

end AntStatements.Ch11
