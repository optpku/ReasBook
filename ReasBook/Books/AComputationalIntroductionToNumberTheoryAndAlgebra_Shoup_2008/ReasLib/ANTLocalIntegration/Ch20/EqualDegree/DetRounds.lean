/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Checkpoint
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Tape

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.EDFAccounting ANTLocal.Ch20.EqualDegreeOutput
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F]

private theorem counted_det_path {P : Program} {s z : State F} {t : ℕ}
    (path : DetPath P s z t) (n : ℕ) :
    countedCost (z,n)=countedCost (s,n) ↔ z.fieldOps=s.fieldOps := by
  simp [countedCost,totalFieldOperations]

theorem initial_checkpoint (f : F[X]) (k : ℕ) (hm : f.Monic) (pos : 0<f.natDegree)
    (hchar : ringChar F=2) :
    ∃ t s, countedRandomRun factorTape (polynomialInput [k,fieldCard F] [f]) t=PMF.pure (s,0) ∧
      Checkpoint f k s [] [f] ∧ s.fieldOps=0 := by
  let W := blockWidth f
  let q := fieldCard F
  let w := fieldWidth F
  obtain ⟨wp,qpow⟩ := characteristicTwo_width (F:=F) hchar
  obtain ⟨first,firstRan,pc,live,ops,space,regs,gap,width,cells⟩ :=
    boot_run factorTape f k q factorTape_sites.startup
  obtain ⟨s,lastRan,done,stay⟩ := width_run factorTape 20 w first factorTape_sites.width
    pc live (regs.card.trans qpow) regs.zero regs.one
  have ran := firstRan.trans lastRan
  refine ⟨15+6*W+(3+(4*w+1)),s,?_,⟨done.pc,done.running,?_,?_,FactorAgenda.initial hm pos,?_,done.counter,?_,?_⟩,
    stay.2.2.1.trans ops⟩
  · rw [←countedPrefix_initial]
    exact ran.counted 0
  · apply regs.transport
    intro r hr
    simp only [strideReg,commonReg,cardReg,poolReg,totalReg,doneReg,sizesReg,ctlZero,ctlOne,
      List.mem_cons,List.not_mem_nil,or_false] at hr
    apply stay.1 r <;> (dsimp only [binaryWidthReg,halfArgumentReg,twoReg]; omega)
  · apply pool_initial_of_slot
    refine ⟨?_,le_rfl,?_⟩
    · rw [stay.1 _ (by decide) (by decide) (by decide)]
      exact width
    · intro i hi
      rw [stay.2.1]
      simpa [poolAddress,blockWidth] using cells i hi
  · rw [GapZero,stay.2.1]
    exact gap
  · exact finite_after_path ran (FiniteMemory.initial _)
  · rw [stay.2.2.2]
    refine space.trans ?_
    exact space_at_most (FactorAgenda.initial hm pos (k:=k))

theorem leaf_round {f g : F[X]} {k n : ℕ} {s : State F} {done tail : List F[X]}
    (live : Checkpoint f k s done (g::tail))
    (sf : Squarefree f) (each : ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree=k)
    (kpos : 0<k) (degree : g.natDegree=k) :
    Nonempty (EDFRound factorTape (EDFReady f k) (energy f k) watch (s,n)) := by
  let W := blockWidth f
  let q := fieldCard F
  let total := (done++g::tail).length
  have current : done.length<total := by simp [total]
  have first := live.pool done.length current
  have slot : FactorSlot s W done.length g := by simpa using first
  let chosen := chosenState s edfHead
  obtain ⟨pick,whereAt,isLive,selected,limit,regs,fields,cost,space⟩ :=
    dispatch_pick factorTape edfHead edfFinish edfPrepare W k q done.length total
      s g factorTape_sites.dispatch live.pc live.live current live.controls slot
  have held : AgendaControls chosen W k q done.length total :=
    chosen_keeps_controls live.controls regs
  have eq : chosen.naturals currentWidthReg=chosen.naturals widthLimitReg := by
    rw [selected.width,limit,degree]
  let z := leafState chosen edfHead
  have leaf := dispatch_leaf factorTape edfHead edfFinish edfPrepare chosen factorTape_sites.dispatch
    whereAt isLive eq held.one
  have next : Checkpoint f k z (done++[g]) tail := by
    refine ⟨rfl,isLive,?_,?_,live.agenda.step_leaf
      (live.agenda.current_leaf sf kpos each degree) degree,?_,?_,finite_after_path (pick.trans leaf) live.memory,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [z,leafState,held.stride,held.common,held.card,held.pool,held.total,held.done,
          held.sizes,held.zero,held.one,total,List.length_append,Nat.add_assoc,Nat.add_left_comm,W,q]
    · have unchanged : FactorPool z W (done++g::tail) := by
        intro i hi
        refine (live.pool i hi).frame ?_ ?_
        · change (Function.update chosen.naturals doneReg (chosen.naturals doneReg+1)) (10000+i)=_
          rw [Function.update_of_ne (by change 10000+i≠205; omega),chosen_keeps_meta regs i]
        · intro _ _
          exact congrFun fields _
      exact unchanged.leaf
    · intro i lo hi
      exact (congrFun fields i).trans (live.gap i lo hi)
    · rw [show z.naturals binaryWidthReg=chosen.naturals binaryWidthReg from by simp [z,leafState]]
      exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans live.fieldWidth
    · exact space.trans_le live.space
  have charged : countedCost (z,n)=countedCost (s,n) :=
    (counted_det_path (pick.trans leaf) n).mpr cost
  refine detRound (by decide : 0<6+3) ((pick.trans leaf).counted n)
    (.inr ⟨done++[g],tail,next⟩) (fun _ => ?_) ?_
  · change watch (s,n)+1≤watch (z,n)
    simp [watch,live.live,next.live,live.controls.done,next.controls.done,charged,List.length_append,add_assoc]
  · rw [energy,energy,statePotential_live live,statePotential_live next,charged]
    exact leaf_cost_potential_drift g tail _ _ _ (le_self_add)

theorem finish_round {f : F[X]} {k n : ℕ} {s : State F} {done : List F[X]}
    (live : Checkpoint f k s done []) (kpos : 0<k) (fpos : 0<f.natDegree) (sf : Squarefree f) :
    Nonempty (EDFRound factorTape (EDFReady f k) (energy f k) watch (s,n)) := by
  have controls : AgendaControls s (blockWidth f) k (fieldCard F) done.length done.length := by
    simpa using live.controls
  have endAt := dispatch_finish factorTape edfHead edfFinish edfPrepare s factorTape_sites.dispatch
    live.pc live.live (controls.done.trans controls.total.symm)
  let atFinish : State F := {s with pc:=edfFinish}
  have originalPool : FactorPool s (blockWidth f) done := by simpa using live.pool
  have finishPool : FactorPool atFinish (blockWidth f) done :=
    fun i hi => (originalPool i hi).frame (z:=atFinish) rfl (fun _ _ => rfl)
  obtain ⟨z,work,closed,ops,space,out⟩ :=
    finish_run factorTape edfFinish k (fieldCard F) f done atFinish factorTape_sites.finish
      rfl live.live fpos (controls.transport (fun _ _ => rfl))
      finishPool live.agenda
  have ran := endAt.trans work
  have valid : factorSpec f k (FieldRAM.readOutput z) := out.symm ▸ live.agenda.final_spec sf
  have bound : z.fieldSpace≤layoutBudget f :=
    space.trans (max_le live.space (by simpa using space_at_most live.agenda))
  refine detRound (by omega) (ran.counted n) (.inl ⟨closed,bound,valid⟩)
    (fun hn => False.elim (hn closed)) ?_
  rw [energy,statePotential_done closed]
  simp only [Nat.cast_zero,mul_zero,add_zero]
  exact (le_of_eq ((counted_det_path ran n).mpr ops)).trans le_self_add

end ANTLocal.Ch20.EDFMachine
end
