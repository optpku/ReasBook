/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Pass
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BlockTrial

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.EDFAccounting
open ANTLocal.Ch20.B2Machine (BlockInput BlockResult blockTrialCode blockTrialCode_length blockTrial_afterSample)
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem memory_after_continuation {P : Program} {u z : State F × ℕ} {ticks : ℕ}
    (ran : continueCountedKernel P ticks u=PMF.pure z) (mem : FiniteMemory u.1) : FiniteMemory z.1 := by
  apply FiniteMemory.countedAdvance P ticks (p:=PMF.pure u)
  · intro a ha
    have eq : a=u := by simpa using ha
    exact eq.symm ▸ mem
  · rw [advance_pure_eq_continuation,ran]
    simp

theorem space_after_continuation {P : Program} {u z : State F × ℕ} {ticks : ℕ}
    (ran : continueCountedKernel P ticks u=PMF.pure z) : u.1.fieldSpace ≤ z.1.fieldSpace := by
  have mono : Observable (countedRandomStep (F:=F) P) (fun a => (a.1.fieldSpace:ℝ≥0∞)) := by
    intro a b hg
    change (a.1.fieldSpace:ℝ≥0∞) ≤ (b.1.fieldSpace:ℝ≥0∞)
    exact_mod_cast (counted_step_resources P a b hg).1
  have hit : z∈(runPrefix (countedRandomStep P) ticks u).support := by
    rw [runPrefix_eq_continuation,ran]
    simp
  exact_mod_cast mono.prefix ticks hit

theorem certified_block_precise {r : ℕ} (P : Program) (pass head ret : ℕ) (f : F[X]) (g : Fin r → F[X])
    (shape : PositiveTape (RandomFieldRAM.deterministicCode P))
    (entryPos : 0 < pass+50)
    (prepare : Placed P pass (passPrepareCode pass head))
    (trial : Placed P (pass+50) (deterministic (blockTrialCode (pass+50) ret)))
    (commit : Placed P ret (commitCode ret pass)) :
    ExecutesBlockWithin (fun e => 2*f.natDegree*e+64*e^2*Nat.size (Fintype.card F)) P pass f g := by
  intro v p s n limit prior tail live inv atLimit pending sample
  let D := f.natDegree
  let e := p.natDegree
  let W := D+1
  let q := Fintype.card F
  have active : p∈prior++p::tail := by simp
  have positive := inv.positive p active
  have fits : e ≤ D := by have := inv.width active; omega
  obtain ⟨a,prep,staged⟩ := pass_prepare P pass head limit s f g prior tail p v prepare live inv atLimit pending sample
  have ports : BlockInput a (pass+50) D e q p v :=
    ⟨staged.ready.here,staged.ready.live,staged.localDegree,staged.sampleAddress,staged.sampleDegree,
      staged.q,staged.log,staged.parity,staged.input,staged.sample.values,staged.sample.extent,
      fun i lo hi => staged.zero i (by omega) (by omega)⟩
  have vd : v.degree < (D:ℕ) := degree_le_natDegree.trans_lt (by exact_mod_cast sample.reduced)
  obtain ⟨b,m,work,result⟩ := blockTrial_afterSample P a n (pass+50) ret D e p v shape entryPos
    trial staged.ready.memory ports positive.2 fits positive.1 rfl vd
  change BlockResult a m ret D e q p (trialLeft v p) at result
  have middle : continueCountedKernel P b (a,n)=PMF.pure (m,n) := by
    simpa only [←advance_pure_eq_continuation] using work
  have bank : 32*W ≤ archivedFieldBase W := by
    exact (Nat.mul_le_mul_right W (by omega : 32 ≤ 128+(prior++p::tail).length+1)).trans
      (archive_after_pool _ _ inv.slotCount)
  have keptBasis : BasisStored f g m := by
    apply staged.ready.basis.frame
    · intro i hi
      apply result.nats
      rcases hi with lo|hi
      · simp only [degreeWidthReg,fieldCardReg,basisCountReg,widthsBaseReg,basisDataReg,inputSpanReg,
          sampleBaseReg,drawBaseReg,scalarTempReg,ctlZero,ctlOne,List.mem_cons,List.not_mem_nil,or_false] at lo
        omega
      · dsimp only [archivedWidthBase] at hi
        omega
    · exact fun i hi => result.frame i (bank.trans hi)
  have keptRegs := staged.ready.controls.transport (fun i hi => result.nats i (by
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hi
    omega))
  have keptPool : FactorPool m W (prior++p::tail) := by
    intro i hi
    refine (staged.ready.pool i hi).frame (result.nats _ (by dsimp only [widthAddress];omega))
      (fun j h => result.frame _ (by dsimp only [poolAddress];omega))
  have keptGap : GapZero m W := fun i lo hi =>
    (result.frame _ (by omega)).trans (staged.ready.gap i lo hi)
  have mSpace : m.fieldSpace ≤ maxSpace D :=
    result.space.trans (max_le staged.ready.space
      ((Nat.mul_le_mul_right W (by decide : 32 ≤ 80)).trans (clearReserve_fits D)))
  have mReady : LiveAt f g m ret prior.length (prior++p::tail) :=
    ⟨result.pc,result.live,keptRegs,keptBasis,keptPool,keptGap,
      (result.nats _ (by decide)).trans staged.ready.width,
      (result.nats _ (by decide)).trans staged.ready.parity,
      memory_after_continuation middle staged.ready.memory,mSpace⟩
  have mSample : SampleLoaded m D v := by
    refine ⟨fun i hi => (result.frame _ (by dsimp only [sampleBase];omega)).trans (staged.sample.values i hi),
      sample.reduced,staged.sample.extent.trans (space_after_continuation middle)⟩
  have eSplit : (trialLeft v p).natDegree ≤ e := by
    apply natDegree_le_of_dvd _ positive.1.ne_zero
    exact ⟨p/trialLeft v p,result.product.symm⟩
  have mInput : SplitReturned f g m ret limit prior tail p v :=
    ⟨mReady,(result.nats _ (by decide)).trans staged.passLimit,
      (result.nats _ (by decide)).trans staged.currentWidth,result.leftDegree,
      fun j hj => result.leftCoefficients j (by omega),
      fun j hj => result.rightCoefficients j (by
        have eq : (p/trialLeft v p).natDegree=e-(trialLeft v p).natDegree := result.rightDegree
        omega),mSample⟩
  obtain ⟨c,z,back,ready,keep,sampled,billed⟩ := commit_run P ret pass limit m f g prior tail p v commit mInput inv
  refine ⟨(6+preparationTicks p.natDegree+5)+(b+c),z,?_,ready,keep,sampled,?_⟩
  · rw [continuation_add,prep.counted,PMF.pure_bind,continuation_add,middle,PMF.pure_bind,back.counted]
  · rw [billed]
    have cost := result.charge
    rw [staged.cost] at cost
    change m.fieldOps ≤ s.fieldOps+(2*D*e+64*e^2*Nat.size q)
    omega

theorem certified_block {r : ℕ} (P : Program) (pass head ret : ℕ) (f : F[X]) (g : Fin r → F[X])
    (shape : PositiveTape (RandomFieldRAM.deterministicCode P))
    (entryPos : 0 < pass+50)
    (prepare : Placed P pass (passPrepareCode pass head))
    (trial : Placed P (pass+50) (deterministic (blockTrialCode (pass+50) ret)))
    (commit : Placed P ret (commitCode ret pass)) :
    ExecutesBlock P pass f g := by
  intro v p s n limit prior tail live inv atLimit pending sample
  obtain ⟨ticks,z,path,ready,cap,loaded,used⟩ :=
    certified_block_precise P pass head ret f g shape entryPos prepare trial commit
      v p s n limit prior tail live inv atLimit pending sample
  refine ⟨ticks,z,path,ready,cap,loaded,used.trans (Nat.add_le_add_left ?_ _)⟩
  let D := f.natDegree
  let e := p.natDegree
  let q := Fintype.card F
  have fits : e ≤ D := by have := inv.width (p:=p) (by simp); omega
  have pow : e^2 ≤ D*e := by rw [pow_two]; exact Nat.mul_le_mul_right e fits
  have hq : Nat.size q ≤ max 1 (Nat.size q) := le_max_right _ _
  have pos : 1 ≤ max 1 (Nat.size q) := le_max_left _ _
  have a : 2*D*e ≤ 2*(D*e)*max 1 (Nat.size q) := by
    simpa only [Nat.mul_assoc,Nat.mul_one] using Nat.mul_le_mul_left (2*(D*e)) pos
  have b := Nat.mul_le_mul (Nat.mul_le_mul_left 64 pow) hq
  calc
    2*D*e+64*e^2*Nat.size q ≤ 2*(D*e)*max 1 (Nat.size q)+64*(D*e)*max 1 (Nat.size q) := Nat.add_le_add a b
    _ = 66*D*max 1 (Nat.size q)*e := by ring
    _ ≤ chargeRate D q*e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end ANTLocal.Ch20.Berlekamp.B2Machine
end
