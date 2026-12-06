/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def passInit : List NatCommand :=
  [.constant doneReg 0,.copy passLimitReg totalReg]

def headCode (entry finish : ℕ) : Program :=
  [det (.branchNatEq totalReg commonReg finish (entry+1))] ++ controlCode passInit

theorem headCode_length (entry finish : ℕ) : (headCode entry finish).length=3 := rfl

private theorem headSite {P : Program} {entry finish : ℕ}
    (loc : Placed P entry (headCode entry finish)) :
    P[entry]?=some (det (.branchNatEq totalReg commonReg finish (entry+1))) := by
  have h := loc 0 (by change 0<3; decide)
  change P[entry+0]?=some _ at h
  simpa using h

theorem head_to_finish {F : Type*} [Field F] (P : Program) (entry finish : ℕ) (s : State F)
    (loc : Placed P entry (headCode entry finish)) (pc : s.pc=entry) (live : s.status=.running)
    (stop : s.naturals totalReg=s.naturals commonReg) :
    DetPath P s {s with pc:=finish} 1 := by
  simpa only [stop,if_true] using eq_branch_run P s (headSite loc) pc live

theorem head_to_sample {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (P : Program) (entry finish done : ℕ) (f : F[X]) (g : Fin r → F[X]) (s : State F)
    (parts : List F[X]) (loc : Placed P entry (headCode entry finish))
    (h : LiveAt f g s entry done parts) (loop : parts.length < r) :
    ∃ z, DetPath P s z 3 ∧ LiveAt f g z (entry+3) 0 parts ∧
      z.naturals passLimitReg=parts.length ∧ z.fieldOps=s.fieldOps := by
  let a : State F := {s with pc:=entry+1}
  let z := controlState passInit a
  have ready : DetPath P s a 1 := by
    simpa only [h.controls.total,h.controls.common,if_neg (Nat.ne_of_lt loop)] using
      eq_branch_run P s (headSite loc) h.here h.live
  obtain ⟨_,body⟩ := placed_append loc
  have run : DetPath P a z 2 := control_run P _ _ _ body rfl h.live
  have ran := ready.trans run
  have still (i : ℕ) (x : i ≠ doneReg) (y : i ≠ passLimitReg) :
      z.naturals i=s.naturals i := by
    simp [z,a,controlState,passInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,
      Function.update_of_ne,x,y]
  have regs : AgendaControls z (f.natDegree+1) r (Fintype.card F) 0 parts.length := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [z,a,controlState,passInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,
        h.controls.stride,h.controls.common,h.controls.card,h.controls.pool,h.controls.total,
        h.controls.one,h.controls.zero,h.controls.sizes]
  have basis : BasisStored f g z := by
    apply h.basis.frame
    · intro i hi
      apply still i
      all_goals
        rcases hi with many | high
        · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
            sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at many
          dsimp only [doneReg,passLimitReg]
          omega
        · dsimp only [archivedWidthBase] at high
          dsimp only [doneReg,passLimitReg]
          omega
    · intro _ _
      rfl
  have keepPool : FactorPool z (f.natDegree+1) parts := by
    intro i hi
    exact (h.pool i hi).frame
      (still _ (by dsimp only [widthAddress,doneReg];omega) (by dsimp only [widthAddress,passLimitReg];omega))
      (fun _ _ => rfl)
  have zPc : z.pc=entry+3 := by
    change (entry+1)+1+1=entry+3
    omega
  refine ⟨z,ran,⟨zPc,h.live,regs,basis,keepPool,h.gap,
    (still _ (by decide) (by decide)).trans h.width,
    (still _ (by decide) (by decide)).trans h.parity,finite_after ran h.memory,h.space⟩,?_,rfl⟩
  simp [z,a,controlState,passInit,NatCommand.apply,NatCommand.copy,NatCommand.effect,
    h.controls.total,h.controls.zero]

end ANTLocal.Ch20.Berlekamp.B2Machine
end
