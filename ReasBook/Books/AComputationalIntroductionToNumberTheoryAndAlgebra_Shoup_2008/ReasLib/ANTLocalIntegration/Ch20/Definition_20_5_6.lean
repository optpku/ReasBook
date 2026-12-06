/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_10

/-! The executed-round bound in Definition 20.5.3 is proportional to
`k³ len(q) * Σ_h ω(h)²`. Its sum over the active rounds uses the S below.
The expected execution bound follows from the expectation of this same work
variable. The two counting identities are the finite equalities in the text. -/
@[expose] public section
open scoped ENNReal
open Polynomial EdFComplexity

namespace ANTLocal.Ch20.EDFPartitions

theorem edf_source_work_chain {F : Type*} [Field F] {r n : ℕ}
    (g : Fin r → F[X]) (a : Prefix r n)
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hDistinct : Function.Injective g) :
    let H := activePrefixBlocks g a
    omegaStepCount F n H = factorSplitTripleSum F n H g ∧
    factorSplitTripleSum F n H g =
      (∑ i : Fin r, ∑ j : Fin r, ∑ t : Fin n, ∑ h ∈ H t, factorSplitIndicator F g i j h) ∧
    factorSplitTripleSum F n H g =
      ∑ i : Fin r, ∑ j : Fin r, factorPairIndex F n H g i j := by sorry

theorem edf_source_expected_work (r : ℕ) (hr : 2 ≤ r) :
    expectedWork r ≤ 8*(r : ℝ≥0∞)^2 := expected_work_quadratic r hr

end ANTLocal.Ch20.EDFPartitions
