/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_7_1

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_7_2_Recovery
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Proposition_4_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

/-! Shoup, §4.6.1. Reconstruct the fraction from the decimal prefix by
running extended Euclid and selecting the first remainder at most M. -/

@[expose] public section

namespace RationalReconstruction

def bobReconstruct (M k b : ℕ) : Option ℚ :=
  ((ANTLocal.Euclid.trace (10 ^ k) b).find? (fun row ↦ row.r ≤ M)).map
    (fun row ↦ Rat.divInt (-row.s) row.t)

/-- In the admissible case Bob obtains the original rational. The terminal
zero remainder is allowed, in particular for the input fraction zero. -/
theorem algorithm_4_7_2_correct (M k s t : ℕ)
    (hk : 1 ≤ k) (hst : s < t) (htM : t ≤ M) (hbig : 2 * M ^ 2 < 10 ^ k) :
    bobReconstruct M k (digitsValue s t k) = some ((s : ℚ) / t) :=
  sorry

/-- For a number in [0,1), the first k digits encode its scaled integer part. -/
theorem digitsValue_eq_highDigits {s t k : ℕ} (_hk : 1 ≤ k) (hst : s < t) :
    digitsValue s t k = highDigits s t k :=
  (DecimalExpansion.prop_4_7_1_highDigits_eq_digitsValue s t k hst).symm


/-- Form the numerator b from the digits in their input order, then run
the prescribed reconstruction. -/
def bobReconstructDigits (M : ℕ) (message : List ℕ) : Option ℚ :=
  bobReconstruct M message.length (message.foldl (fun acc d ↦ 10 * acc + d) 0)

theorem bobReconstructDigits_correct (M k s t : ℕ)
    (hk : 1 ≤ k) (hst : s < t) (htM : t ≤ M) (hbig : 2 * M ^ 2 < 10 ^ k) :
    bobReconstructDigits M (DigitExpansion.aliceDigitArray s t k) = some ((s : ℚ) / t) := by
  sorry

end RationalReconstruction
