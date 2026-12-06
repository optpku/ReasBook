/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_4_FactorPairCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_3

/-! PDF page 553. The pair indicator counts exactly one block per round while
the two factors are together. Refinement means that these rounds form an
initial segment, whose length is the last common-block round. -/
@[expose] public section
open scoped Classical
open Polynomial EdFComplexity

namespace ANTLocal.Ch20.EDFPartitions

noncomputable def activePrefixBlocks {F : Type*} [Field F] {r n : ℕ}
    (g : Fin r → F[X]) (a : Prefix r n) (t : Fin n) : Finset F[X] :=
  if Active (initialPrefix a t) then prefixBlocks g (initialPrefix a t) else ∅

theorem actual_blocks_refine {F : Type*} [Field F] {r n : ℕ}
    (g : Fin r → F[X]) (a : Prefix r n)
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hDistinct : Function.Injective g) :
    RefiningFactorBlocks F (activePrefixBlocks g a) g := by sorry

theorem actual_pair_index_and_work {F : Type*} [Field F] {r n : ℕ}
    (g : Fin r → F[X]) (a : Prefix r n)
    (hg : ∀ i, (g i).Monic ∧ Irreducible (g i)) (hDistinct : Function.Injective g) :
    (∀ i j : Fin r, factorPairIndex F n (activePrefixBlocks g a) g i j =
      pairIterations a i j) ∧
    omegaStepCount F n (activePrefixBlocks g a) = totalWork a ∧
    totalWork a = ∑ i : Fin r, ∑ j : Fin r,
      factorPairIndex F n (activePrefixBlocks g a) g i j := by sorry

end ANTLocal.Ch20.EDFPartitions
