/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_4_1

/-! The opening of §10.4 identifies equivalence with efficient reductions
in both directions between factoring and computing Euler's totient. -/

@[expose] public section
namespace Ch10

/-- The factoring–totient equivalence consists of two polynomial-time
oracle reductions with the specified factor-list and totient outputs. -/
def FactoringTotientEquivalent : Prop :=
  ANTLocal.Ch10.TotientReduction.FactoringFromTotient ∧
    ANTLocal.Ch10.TotientReduction.TotientFromFactoring

theorem definition_10_4_1_factoring_totient_equivalent : FactoringTotientEquivalent :=
  factorization_totient_equivalent

end Ch10
