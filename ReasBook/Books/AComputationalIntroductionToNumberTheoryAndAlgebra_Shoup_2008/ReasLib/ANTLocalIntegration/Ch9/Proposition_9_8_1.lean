/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored

@[expose] public section
open scoped ENNReal
namespace AntStatements.Ch9

/-- Equation (9.4) multiplies the actual successive uniform transition
probabilities. Including the terminal value 1 does not affect the product. -/
theorem sourceRS_exact_sequence_mass (m : ℕ) (hm : 2 ≤ m) (ns : SourceRSPath m) :
    sourceRSPathLaw m (by omega) ns = ((m : ℝ≥0∞) * (ns.val.prod : ℝ≥0∞))⁻¹ := by
  change sourceRSTraceWeight m ns.val = _
  have h := ns.property
  generalize ns.val = xs at h ⊢
  clear ns hm
  induction xs generalizing m with
  | nil => exact (show False from h).elim
  | cons a tail ih =>
    by_cases ha : a = 1
    · subst a
      have ht : tail = [] := by simpa [sourceRSValid] using h.2.2
      subst tail
      simp [sourceRSTraceWeight]
    · have ht : sourceRSValid a tail := by simpa [ha] using h.2.2
      rw [sourceRSTraceWeight, ih a ht, List.prod_cons, Nat.cast_mul]
      rw [← ENNReal.mul_inv
        (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top a) (ENNReal.natCast_ne_top tail.prod)))
        (Or.inl (ENNReal.natCast_ne_top m))]

end AntStatements.Ch9
