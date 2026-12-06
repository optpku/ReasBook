/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseCost
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseRoundTransfer
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation ANTLocal.Ch20.Berlekamp.B2Machine

theorem combined_verified {F : Type*} [Field F] [Fintype F] (f : F[X])
    (mf : f.Monic) (sf : Squarefree f) (pos : 0<f.natDegree) :
    let D := f.natDegree
    let I := polynomialInput [Fintype.card F] [f]
    CountedRandomFieldRAM.LasVegasWithin combinedTape I (CompleteFactorization f)
      (8192*(D^3+D^2*Nat.size D*Nat.size (Fintype.card F))) (8192*(D+1)^2) ∧
    ∀ fuel s, s ∈ (RandomFieldRAM.run combinedTape I fuel).support → s.status=.done →
      I.fields.length+D^2 ≤ s.fieldSpace :=
  combined_bound_of_transport f mf sf pos fun _ _ _ s pc old =>
    transfer_round combinedTape (fun i lo hi => combined_sites.agree i (by omega) hi) s pc old

end ANTLocal.Ch20.Berlekamp.Handoff
end
