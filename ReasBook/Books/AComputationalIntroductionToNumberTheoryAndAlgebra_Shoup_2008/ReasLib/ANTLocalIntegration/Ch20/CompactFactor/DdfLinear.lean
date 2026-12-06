/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial EdFComplexity ANTLocal.Computation FieldRAM ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.DistinctDegree
attribute [local irreducible] FieldRAM.run
/-- All accesses of the ordinary distinct-degree tape, including its output, fit
in thirteen field cells per input degree plus ten fixed cells. -/
theorem ddf_linear {F : Type*} [Field F] [Fintype F] [DecidableEq F] (D : DdfLoop F) :
    ∃ out factors, factorizationOutput out factors ∧ distinctDegreeDecomposition D.f factors ∧
      ComputesWithWorkspace ddfProgram (polynomialInput [Fintype.card F] [D.f]) out
        (56*D.f.natDegree^3*Nat.size (Fintype.card F)) (13*D.f.natDegree+10) := by
  let q := Fintype.card F
  let n := D.f.natDegree
  let input := polynomialInput [q] [D.f]
  let B := 56*n^2*Nat.size q
  let room := ddfWorkspace n
  obtain ⟨init,initOps,initSpace⟩ := ddfFixedCode_initial ddfTail D
  have step : ∀ time S, DdfReady (run ddfProgram input time) D.f.natDegree S → SweepLaw D.f S → sweepGuard S →
      ∃ fuel, DdfReady (run ddfProgram input (time+fuel)) D.f.natDegree (ddfStep q S) ∧
        (run ddfProgram input (time+fuel)).fieldOps ≤ (run ddfProgram input time).fieldOps+B ∧
        (run ddfProgram input (time+fuel)).fieldSpace ≤ max (run ddfProgram input time).fieldSpace room := by
    intro time S ready law active
    obtain ⟨fuel,h,ops,space⟩ := ddfProgram_next input D.f D.monic.ne_zero S time ready law active
    have smaller := law.residual_degree_le D.monic.ne_zero
    have scale : 56*S.f.natDegree^2*Nat.size q ≤ B :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left smaller 2))
    exact ⟨fuel,h,ops.trans (Nat.add_le_add_left scale _),space⟩
  have stop : ∀ time S, DdfReady (run ddfProgram input time) D.f.natDegree S → SweepLaw D.f S → ¬sweepGuard S →
      ∃ fuel, (run ddfProgram input (time+fuel)).status=.done ∧
        factorizationOutput (readOutput (run ddfProgram input (time+fuel))) (sweepOutput S) ∧
        (run ddfProgram input (time+fuel)).fieldOps ≤ (run ddfProgram input time).fieldOps+0 ∧
        (run ddfProgram input (time+fuel)).fieldSpace ≤ max (run ddfProgram input time).fieldSpace room := by
    intro time S ready law inactive
    obtain ⟨fuel,done,out,ops,space⟩ := ddfProgram_finish input D.f D.monic.ne_zero S time ready law inactive
    exact ⟨fuel,done,out,by rw [ops,Nat.add_zero],space⟩
  have z0 : (ddfInit D).k=0 := init.processed.symm.trans
    (ddfInitialCode_correct (ddfFixedCode ddfTail) D.f (Fintype.card F) (ddfFixedCode_fetch ddfTail).init).r73
  have used : (ddfInit D).k≤n := z0 ▸ Nat.zero_le _
  obtain ⟨time,factors,_,done,out,decomp,ops,space⟩ := sweep_machine ddfProgram input D.f
    D.monic.ne_zero (fun (s : State F) S => DdfReady s D.f.natDegree S) B 0 room step stop 12 (ddfInit D) init (sweep_init D) used
  refine ⟨readOutput (run ddfProgram input time),factors,out,decomp,computes_from_final done ?_ ?_⟩
  · have start : (run ddfProgram input 12).fieldOps=0 := initOps
    rw [start,Nat.zero_add,Nat.add_zero,z0,Nat.sub_zero] at ops
    exact ops.trans (by dsimp [B,n,q]; ring_nf; exact le_rfl)
  · have start : (run ddfProgram input 12).fieldSpace=n+3 := initSpace
    have cap := ddfWorkspace_bounds n
    have bound : (run ddfProgram input time).fieldSpace≤ddfWorkspace n := by
      simpa only [start,room,max_eq_right cap.1] using space
    exact bound.trans ((by dsimp [ddfWorkspace,factorFieldBase];omega : ddfWorkspace n ≤ 13*n+10).trans (Nat.le_add_left _ _))

end ANTLocal.Ch20.CompactFactor
end
