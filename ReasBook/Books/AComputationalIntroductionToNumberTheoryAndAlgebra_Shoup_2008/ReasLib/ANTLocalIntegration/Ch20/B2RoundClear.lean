/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundExec
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BasisInit

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def clearCode : Program := controlCode gapPorts ++ zeroCode (dispatchAt+4)

structure AfterClear {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (ps : List F[X]) (s : State F) : Prop where
  pc : s.pc=1509
  live : s.status=.running
  basis : BasisStored f g s
  pool : FactorPool s (f.natDegree+1) ps
  draws : ∀ j : Fin r, s.fields (drawBase (f.natDegree+1)+j)=c j
  count : s.naturals 393=ps.length
  space : s.fieldSpace ≤ maxSpace f.natDegree
  gap : GapZero s (f.natDegree+1)

theorem clear_run {F : Type*} [Field F] [Fintype F] {r : ℕ} (f : F[X]) (g : Fin r → F[X])
    (c : Fin r → F) (ps : List F[X]) (P : Program) (s : State F)
    (loc : Placed P dispatchAt clearCode) (h : ReadyForSum f g c ps s) :
    ∃ z, DetPath P s z (4+(5*(16*(f.natDegree+1))+1)) ∧
      AfterClear f g c ps z ∧ z.fieldOps=s.fieldOps := by
  obtain ⟨config,clear⟩ := placed_append loc
  have pc := h.pc
  have live := h.live
  have stored := h.basis
  let w := f.natDegree+1
  let m := controlState gapPorts s
  have wpos : 0 < w := by unfold w; omega
  have gapBelow : 80*w ≤ archivedFieldBase w := by
    have b := Nat.mul_le_mul_left (512*w) wpos
    nlinarith only [b]
  have prep : DetPath P s m 4 := control_run P _ _ _ config pc live
  have go : ZeroAt m 1504 (64*w) (16*w) := by
    refine ⟨?_,live,?_,?_,?_,?_⟩
    · rw [(controlledState_frame gapPorts s).1,pc]
      rfl
    all_goals simp [m,controlState,gapPorts,NatCommand.apply,NatCommand.effect,stored.width,stored.zero,stored.one,w]
  obtain ⟨z,path,close,keep,ops,space,zero,frame⟩ := zero_run P 1504 (64*w) (16*w) m clear go
  have regs (i : ℕ) (a : i ≠ zeroPtr) (b : i ≠ zeroLen) : z.naturals i=s.naturals i := by
    rw [keep _ a b]
    simp [m,controlState,gapPorts,NatCommand.apply,NatCommand.effect,Function.update_of_ne,a,b]
  have archived : BasisStored f g z := by
    apply stored.frame
    · intro j h
      apply regs
      · rcases h with lo|hi
        · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
            sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at lo
          dsimp only [zeroPtr]
          omega
        · dsimp only [archivedWidthBase,w,zeroPtr] at *
          omega
      · rcases h with lo|hi
        · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
            sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at lo
          dsimp only [zeroLen]
          omega
        · dsimp only [archivedWidthBase,w,zeroLen] at *
          omega
    · intro j high
      change archivedFieldBase w ≤ j at high
      exact frame j (.inr (by omega))
  have keptPool : FactorPool z w ps := by
    intro i hi
    apply (h.pool i hi).frame
    · apply regs <;> dsimp only [widthAddress,zeroPtr,zeroLen] <;> omega
    · intro j hj
      apply frame
      right
      change 64*w+16*w≤128*w+i*w+j
      omega
  have gap : GapZero z w := by
    intro i lo hi
    change 64*w ≤ i at lo
    change i < 80*w at hi
    rw [←show 64*w+(i-64*w)=i by omega]
    exact zero _ (by omega)
  refine ⟨z,prep.trans path,⟨close.pc,close.live,archived,keptPool,?_,
    (regs _ (by decide) (by decide)).trans h.count,?_,gap⟩,ops⟩
  · intro i
    have eq := frame (drawBase w+i.val) (.inr (by dsimp only [drawBase];omega))
    exact eq.trans (h.draws i)
  · apply space.trans
    change max s.fieldSpace (64*w+16*w)≤maxSpace f.natDegree
    apply max_le h.space
    rw [show 64*w+16*w = 80*w by omega]
    exact clearReserve_fits _

end ANTLocal.Ch20.Berlekamp.B2Machine
