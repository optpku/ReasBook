/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Control
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Replace

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine

def blockSetup : List NatCommand :=
  [.copy 133 sampleBaseReg,.sub 134 strideReg ctlOne,.copy 135 cardReg,
   .copy 136 binaryWidthReg,.copy 137 parityReg]

def passPrepareCode (entry nextRound : ℕ) : Program :=
  [det (.branchNatEq doneReg passLimitReg nextRound (entry+1))] ++
    (controlCode chooseSlot ++ (prepareCode (entry+6) ++ controlCode blockSetup))

theorem passPrepareCode_length (entry next : ℕ) : (passPrepareCode entry next).length=50 := rfl

structure SampleLoaded {F : Type*} [Field F] (s : State F) (D : ℕ) (v : F[X]) : Prop where
  values : ∀ i < D, s.fields (sampleBase (D+1)+i)=v.coeff i
  reduced : v.natDegree < D
  extent : sampleBase (D+1)+D ≤ s.fieldSpace

structure BlockPrepared {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (s z : State F) (entry limit : ℕ)
    (finished tail : List F[X]) (p v : F[X]) : Prop where
  ready : LiveAt f g z (entry+50) finished.length (finished++p::tail)
  passLimit : z.naturals passLimitReg=limit
  currentWidth : z.naturals currentWidthReg=p.natDegree+1
  localDegree : z.naturals 120=p.natDegree
  sampleAddress : z.naturals 133=sampleBase (f.natDegree+1)
  sampleDegree : z.naturals 134=f.natDegree
  q : z.naturals 135=Fintype.card F
  log : z.naturals 136=Nat.log 2 (Fintype.card F)
  parity : z.naturals 137=Fintype.card F%2
  input : ∀ i < p.natDegree+1, z.fields i=p.coeff i
  zero : ∀ i, p.natDegree+1 ≤ i → i < 12*p.natDegree+4 → z.fields i=0
  sample : SampleLoaded z f.natDegree v
  cost : z.fieldOps=s.fieldOps

private theorem guardSite {P : Program} {entry next : ℕ}
    (h : Placed P entry (passPrepareCode entry next)) :
    P[entry]?=some (det (.branchNatEq doneReg passLimitReg next (entry+1))) := by
  have find := h 0 (by change 0 < 50; decide)
  change P[entry+0]?=some _ at find
  simpa using find

theorem pass_exit {F : Type*} [Field F] (P : Program) (entry next : ℕ) (s : State F)
    (loc : Placed P entry (passPrepareCode entry next)) (pc : s.pc=entry)
    (live : s.status=.running) (limit : s.naturals doneReg=s.naturals passLimitReg) :
    DetPath P s {s with pc:=next} 1 := by
  simpa only [limit,if_true] using eq_branch_run P s (guardSite loc) pc live

theorem pass_prepare {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (P : Program) (entry next limit : ℕ) (s : State F)
    (f : F[X]) (g : Fin r → F[X]) (finished tail : List F[X]) (p v : F[X])
    (loc : Placed P entry (passPrepareCode entry next))
    (h : LiveAt f g s entry finished.length (finished++p::tail))
    (agenda : BlockAgenda f (finished++p::tail))
    (stop : s.naturals passLimitReg=limit) (nonempty : finished.length < limit)
    (sample : SampleLoaded s f.natDegree v) :
    ∃ z, DetPath P s z (6+preparationTicks p.natDegree+5) ∧
      BlockPrepared f g s z entry limit finished tail p v := by
  let W := f.natDegree+1
  let e := p.natDegree
  let total := (finished++p::tail).length
  let a : State F := {s with pc:=entry+1}
  let b := controlState chooseSlot a
  have pick : DetPath P s a 1 := by
    have unequal : finished.length ≠ limit := Nat.ne_of_lt nonempty
    simpa only [h.controls.done,stop,if_neg unequal] using eq_branch_run P s (guardSite loc) h.here h.live
  obtain ⟨_,rest⟩ := placed_append loc
  obtain ⟨choose,rest⟩ := placed_append rest
  obtain ⟨prep,setup⟩ := placed_append rest
  have chooseRan : DetPath P a b 5 := control_run P _ _ _ choose rfl h.live
  have active : finished.length < total := by simp [total]
  have slot : FactorSlot s W finished.length p := by simpa using h.pool finished.length active
  have natFrame (i : ℕ) (a₁ : i ≠ temporaryIndexReg) (a₂ : i ≠ currentWidthReg)
      (a₃ : i ≠ currentAddrReg) (a₄ : i ≠ widthLimitReg) : b.naturals i=s.naturals i :=
    chosen_frame a i ⟨a₁,a₂,a₃,a₄⟩
  have regs := chosen_keeps_controls h.controls natFrame
  have unchanged (i : ℕ) (hi : 260 ≤ i) : b.naturals i=s.naturals i := by
    apply natFrame i <;> (dsimp only [temporaryIndexReg,currentWidthReg,currentAddrReg,widthLimitReg]; omega)
  have picked : SlotControls b W finished.length e := by
    refine ⟨?_,?_⟩
    · simp [b,a,controlState,chooseSlot,NatCommand.apply,NatCommand.effect,h.controls.done,
        h.controls.pool,h.controls.stride,poolAddress,W]
    · simp [b,a,controlState,chooseSlot,NatCommand.apply,NatCommand.effect,h.controls.done,
        h.controls.sizes,widthAddress,e,
        Function.update_of_ne (by change 10000+finished.length ≠ 210; omega :
          10000+finished.length ≠ temporaryIndexReg)]
      exact slot.width
  have localSlot : FactorSlot b W finished.length p :=
    slot.frame (chosen_keeps_meta natFrame _) (fun _ _ => rfl)
  have bin : b.naturals binaryWidthReg=Nat.log 2 (Fintype.card F) :=
    (natFrame _ (by decide) (by decide) (by decide) (by decide)).trans h.width
  have prepSite : Placed P (entry+6) (prepareCode (entry+6)) := prep
  obtain ⟨c,prepped,ready⟩ := prepare_run P (entry+6) W r (Fintype.card F) finished.length total
    (Nat.log 2 (Fintype.card F)) b p prepSite rfl h.live regs bin picked localSlot h.gap
  have setSite : Placed P (entry+45) (controlCode blockSetup) := setup
  have cPc : c.pc=entry+45 := by rw [ready.pc]
  let z := controlState blockSetup c
  have setRan : DetPath P c z 5 := control_run P _ _ _ setSite cPc ready.running
  have ran := (pick.trans chooseRan).trans (prepped.trans setRan)
  have hNat (i : ℕ) (safe : 138 ≤ i) (x : i ≠ moveSrc) (y : i ≠ moveDst) (zz : i ≠ moveCount) :
      z.naturals i=b.naturals i := by
    have keep : z.naturals i=c.naturals i := by
      simp (disch:=omega) [z,controlState,blockSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect]
    rw [keep]
    exact ready.regs i (by omega) x y zz
  have hLow (i : ℕ) (safe : i=120) : z.naturals i=c.naturals i := by
    subst i
    simp [z,controlState,blockSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect]
  have hField (i : ℕ) (hi : 12*e+4 ≤ i) : z.fields i=s.fields i := ready.external i hi
  have cNat (i : ℕ) (safe : 138 ≤ i) (x : i ≠ moveSrc) (y : i ≠ moveDst) (zz : i ≠ moveCount) :
      c.naturals i=b.naturals i := ready.regs i (by omega) x y zz
  have cWidth : c.naturals strideReg=W :=
    (cNat _ (by decide) (by decide) (by decide) (by decide)).trans regs.stride
  have cQ : c.naturals cardReg=Fintype.card F :=
    (cNat _ (by decide) (by decide) (by decide) (by decide)).trans regs.card
  have cLog : c.naturals binaryWidthReg=Nat.log 2 (Fintype.card F) :=
    (cNat _ (by decide) (by decide) (by decide) (by decide)).trans bin
  have cParity : c.naturals parityReg=Fintype.card F%2 :=
    ((cNat _ (by decide) (by decide) (by decide) (by decide)).trans
      (unchanged _ (by decide))).trans h.parity
  have cSample : c.naturals sampleBaseReg=sampleBase W :=
    ((cNat _ (by decide) (by decide) (by decide) (by decide)).trans
      (unchanged _ (by decide))).trans h.basis.sample
  have cZero : c.naturals ctlZero=0 :=
    (cNat _ (by decide) (by decide) (by decide) (by decide)).trans regs.zero
  have cOne : c.naturals ctlOne=1 :=
    (cNat _ (by decide) (by decide) (by decide) (by decide)).trans regs.one
  have low : 12*e+4 ≤ 64*W := by have := slot.span; omega
  have safe : z.fieldSpace ≤ maxSpace f.natDegree := by
    apply ready.space.trans
    rw [regs.done]
    refine max_le h.space (max_le ?_ (clearReserve_fits _))
    exact (poolAddress_space active slot.span).trans (by
      exact (Nat.mul_le_mul_right W (by omega)).trans (poolBelowBudget agenda))
  have transported : AgendaControls z W r (Fintype.card F) finished.length total := by
    apply regs.transport
    intro i hi
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hi
    apply hNat i <;> (try dsimp only [moveSrc,moveDst,moveCount]) <;> omega
  have keepHigh (i : ℕ) (hi : 260 ≤ i) : z.naturals i=s.naturals i := by
    refine (hNat i ?_ ?_ ?_ ?_).trans (unchanged i hi) <;>
      (try dsimp only [moveSrc,moveDst,moveCount]) <;> omega
  have pastArchive : 12*e+4 ≤ archivedFieldBase W := by
    refine low.trans ?_
    refine (Nat.mul_le_mul_right W (by omega : 64 ≤ 128+(finished++p::tail).length+1)).trans ?_
    exact archive_after_pool _ _ agenda.slotCount
  have zBasis : BasisStored f g z := by
    apply h.basis.frame
    · intro i hi
      rcases hi with controls | highAddr
      · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
          sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at controls
        rcases controls with h₁|h₁|h₁|h₁|h₁|h₁|h₁|h₁|h₁|h₁|h₁ <;> rw [h₁]
        all_goals
          first
          | apply keepHigh; decide
          | exact (hNat _ (by decide) (by decide) (by decide) (by decide)).trans
                (natFrame _ (by decide) (by decide) (by decide) (by decide))
      · apply keepHigh
        dsimp only [archivedWidthBase] at highAddr
        omega
    · intro i hi
      exact hField _ (pastArchive.trans hi)
  have zPool : FactorPool z W (finished++p::tail) := by
    intro i hi
    refine (h.pool i hi).frame (keepHigh _ (by dsimp only [widthAddress]; omega)) (fun j _ => ?_)
    exact hField _ (by dsimp only [poolAddress];omega)
  have zGap : GapZero z W := fun i lo hi => (hField i (low.trans lo)).trans (h.gap i lo hi)
  have zWidth : z.naturals binaryWidthReg=Nat.log 2 (Fintype.card F) :=
    (hNat _ (by decide) (by decide) (by decide) (by decide)).trans bin
  have zParity := (keepHigh parityReg (by decide)).trans h.parity
  have endPc : z.pc=entry+50 := by
    change _=_
    rw [(controlledState_frame blockSetup c).1,cPc]
    rfl
  have current : z.naturals currentWidthReg=e+1 :=
    (hNat _ (by decide) (by decide) (by decide) (by decide)).trans picked.width
  refine ⟨z,by simpa only [← Nat.add_assoc] using ran,⟨
    ⟨endPc,ready.running,transported,zBasis,zPool,zGap,zWidth,zParity,finite_after ran h.memory,safe⟩,
    (keepHigh _ (by decide)).trans stop,current,(hLow 120 rfl).trans ready.ports.width,?_,?_,?_,?_,?_,
    ready.coefficients,ready.cleared,⟨?_,sample.reduced,sample.extent.trans (space_after ran)⟩,ready.charge⟩⟩
  all_goals try simp [z,controlState,blockSetup,NatCommand.apply,NatCommand.copy,NatCommand.effect,
    cWidth,cQ,cLog,cParity,cSample,cZero,cOne,W]
  intro i hi
  exact (hField _ (by dsimp only [sampleBase];omega)).trans (sample.values i hi)

end ANTLocal.Ch20.Berlekamp.B2Machine
end
