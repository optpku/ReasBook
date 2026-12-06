/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.UnresolvedPairs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.DyadicPotential

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Ch20.Berlekamp.Probability
open ANTLocal.Ch20.Proposal.TrialAccounting
open scoped Classical BigOperators ENNReal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The actual completed pass contracts expected unresolved ordered pairs,
under the literal uniform coordinate load used by the B2 tape. -/
theorem unresolvedPairs_expected {ι : Type*} [Fintype ι] {r : ℕ}
    (p : ι→F[X]) {f : F[X]} {g : Fin r→F[X]} {parts : List F[X]}
    (agenda : BlockAgenda f parts) (sf : Squarefree f)
    (irred : ∀ i, Irreducible (p i)) (e : (Fin r→F) ≃ (ι→F))
    (coords : ∀ a i, AdjoinRoot.mk (p i) (samplePolynomial g a) =
      algebraMap F (AdjoinRoot (p i)) (e a i)) :
    mean (PMF.uniformOfFintype (Fin r→F))
      (fun a => ((unresolvedPairs p (passResult (samplePolynomial g a) [] parts [])).card : ℝ≥0∞))
      ≤ (5/9:ℝ≥0∞)*((unresolvedPairs p parts).card:ℝ≥0∞) := by
  classical
  let draw := PMF.uniformOfFintype (Fin r→F)
  let old := unresolvedPairs p parts
  let remaining (a : Fin r→F) := unresolvedPairs p (passResult (samplePolynomial g a) [] parts [])
  refine mean_finset_card_le draw old remaining
    (fun a => unresolvedPairs_after_subset p agenda sf) (5/9) ?_
  intro ij member
  have ne := ((mem_unresolvedPairs p parts ij).mp member).1
  refine (mean_mono_support (p:=draw)
    (g:=fun a => if Agree (splitterZero F) (e a ij.1) (e a ij.2) then 1 else 0)
    (fun a _ => ?_)).trans (pair_agreement_mean e ij.1 ij.2 ne)
  by_cases hs : ij∈remaining a
  · simp only [if_pos hs,if_pos (unresolvedPairs_after_agree p agenda sf irred e coords a ij hs),le_refl]
  · simp only [if_neg hs,zero_le]

end ANTLocal.Ch20.Berlekamp.B2Machine
end
