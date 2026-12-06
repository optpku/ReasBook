/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.BlockExecution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.FinishPack

@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.B2Machine
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Proposal
open ANTLocal.Ch20.B2Machine (blockTrialCode reduced_test_monicGCD)
open scoped Classical

open ANTLocal.Ch20.Berlekamp.Machine

abbrev dispatchAt := 1500
structure ReadyForSum {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (c : Fin r → F) (ps : List F[X]) (s : State F) : Prop where
  pc : s.pc=dispatchAt
  live : s.status=.running
  basis : BasisStored f g s
  pool : FactorPool s (f.natDegree+1) ps
  draws : ∀ j : Fin r, s.fields (drawBase (f.natDegree+1)+j)=c j
  count : s.naturals 393=ps.length
  space : s.fieldSpace ≤ maxSpace f.natDegree

abbrev detPassAt := 2048
abbrev detTrialAt := detPassAt+50
abbrev detCommitAt := detPassAt+484
abbrev detFinishAt := detPassAt+519

/-- A single deterministic sweep. The last block returns to the packing program. -/
def detRoundTail : Program :=
  passPrepareCode detPassAt detFinishAt ++ (deterministic (blockTrialCode detTrialAt detCommitAt) ++
    (commitCode detCommitAt detPassAt ++ finishCode detFinishAt))

private theorem pieces_iff {F : Type*} [Field F] [Fintype F]
    (v p z : F[X]) (pm : p.Monic) :
    (z=firstPiece v p ∨ z∈extraPiece v p) ↔
      z ∈ (let d := monicGCD (((splitter F).comp (v%ₘp))%ₘp) p
           if d=1 ∨ d=p then {p} else {d,p/d} : Finset F[X]) := by
  let d := trialLeft v p
  obtain ⟨md,mq,prod,_⟩ := split_outputs pm ((splitter F).comp v)
  change d.Monic at md
  change (p/d).Monic at mq
  change d*(p/d)=p at prod
  have equival : Proper v p ↔ ¬(d=1 ∨ d=p) := by
    constructor
    · rintro ⟨a,b⟩ (h|h)
      · change 0<d.natDegree at a
        simp [h] at a
      · change 0<(p/d).natDegree at b
        simp [h,EuclideanDomain.div_self pm.ne_zero] at b
    · intro h
      constructor
      · exact Nat.pos_of_ne_zero (fun hz => h (.inl (md.natDegree_eq_zero.mp hz)))
      · apply Nat.pos_of_ne_zero
        intro hz
        have one := mq.natDegree_eq_zero.mp hz
        exact h (.inr (by simpa only [one,mul_one] using prod))
  have val : monicGCD (((splitter F).comp (v%ₘp))%ₘp) p = d :=
    reduced_test_monicGCD p v (splitter F) pm
  dsimp only
  rw [val]
  by_cases proper : Proper v p
  · simp [firstPiece,extraPiece,proper,equival.mp proper,d]
  · have trivial : d=1 ∨ d=p := Classical.byContradiction (fun n => proper (equival.mpr n))
    simp [firstPiece,extraPiece,proper,trivial]

private theorem passResult_toFinset {F : Type*} [Field F] [Fintype F]
    (v : F[X]) (H : Finset F[X]) (good : ∀ p ∈ H, p.Monic) :
    (passResult v [] H.toList []).toFinset=b2Iteration v H := by
  ext z
  simp only [List.mem_toFinset,passResult,List.nil_append,List.mem_append,List.mem_map,
    List.mem_flatten,Finset.mem_toList,b2Iteration,Finset.mem_biUnion]
  constructor
  · rintro (⟨p,hp,eq⟩|⟨xs,⟨p,hp,rfl⟩,hx⟩)
    · exact ⟨p,hp,(pieces_iff v p z (good p hp)).mp (.inl eq.symm)⟩
    · exact ⟨p,hp,(pieces_iff v p z (good p hp)).mp (.inr hx)⟩
  · rintro ⟨p,hp,hz⟩
    rcases (pieces_iff v p z (good p hp)).mpr hz with eq|extra
    · exact .inl ⟨p,hp,eq.symm⟩
    · exact .inr ⟨_,⟨p,hp,rfl⟩,extra⟩

theorem run_of_deterministic_continuation {F : Type*} [Field F] [Fintype F]
    (code : FieldRAM.Program) (input : FieldRAM.Input F) (t ticks : ℕ) (z : FieldRAM.State F)
    (ran : continueCountedKernel (deterministic code) ticks (FieldRAM.run code input t,0)=PMF.pure (z,0)) :
    FieldRAM.run code input (t+ticks)=z := by
  have proj : RandomFieldRAM.deterministicCode (deterministic code)=code := by
    simp [deterministic,RandomFieldRAM.deterministicCode,det,List.map_map,Function.comp_def]
  have detRun := continueCountedKernel_eq_run (deterministic code) input t 0 ticks (fun k _ a => by
    simp only [deterministic,List.getElem?_map]
    cases code[(FieldRAM.run (RandomFieldRAM.deterministicCode (deterministic code)) input (t+k)).pc]? <;>
      simp [det])
  rw [proj,ran] at detRun
  have hit : (z,0) ∈ (PMF.pure (FieldRAM.run code input (t+ticks),0)).support := by
    rw [←detRun]
    simp
  have eq : (z,0) = (FieldRAM.run code input (t+ticks),0) := by simpa using hit
  exact (congrArg Prod.fst eq).symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem detRoundTail_afterSample {F : Type*} [Field F] [Fintype F] {r archiveRank : ℕ}
    (code : FieldRAM.Program) (input : FieldRAM.Input F) (t : ℕ) (f : F[X])
    (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X]) (rows : Fin archiveRank → F[X])
    (shape : PositiveTape code) (tape : Placed (deterministic code) detPassAt detRoundTail)
    (sf : Squarefree f) (pos : 0<f.natDegree) (agenda : BlockAgenda f H.toList)
    (start : LiveAt f rows (FieldRAM.run code input t) detPassAt 0 H.toList)
    (cap : (FieldRAM.run code input t).naturals passLimitReg=H.card)
    (sample : SampleLoaded (FieldRAM.run code input t) f.natDegree (samplePolynomial g c)) :
    ∃ (fuel : ℕ) (parts : List F[X]), let z := FieldRAM.run code input (t+fuel)
      parts.Nodup ∧ parts.toFinset=b2Iteration (samplePolynomial g c) H ∧
      z.status=.done ∧ factorizationOutput (FieldRAM.readOutput z) (parts.map fun h => (h,1)) ∧
      z.fieldOps ≤ (FieldRAM.run code input t).fieldOps +
        2*f.natDegree*(∑ p ∈ H,p.natDegree)+
        64*Nat.size (Fintype.card F)*(∑ p ∈ H,p.natDegree^2) ∧
      z.fieldSpace ≤ maxSpace f.natDegree := by
  let P := deterministic code
  obtain ⟨prep,more⟩ := placed_append tape
  obtain ⟨trial,more⟩ := placed_append more
  obtain ⟨commit,finish⟩ := placed_append more
  have shaped : PositiveTape (RandomFieldRAM.deterministicCode P) := by
    simpa [P,deterministic,RandomFieldRAM.deterministicCode,det,List.map_map,Function.comp_def] using shape
  let charge := fun e : ℕ => 2*f.natDegree*e+64*e^2*Nat.size (Fintype.card F)
  have body : ExecutesBlockWithin charge P detPassAt f rows :=
    certified_block_precise P detPassAt detFinishAt detCommitAt f rows shaped (by decide) prep trial commit
  let v := samplePolynomial g c
  let parts := passResult v [] H.toList []
  obtain ⟨n,m,ran,next,factors,cost⟩ :=
    run_pass_within charge P detPassAt detFinishAt f rows prep body v 0 H.card [] H.toList []
      (FieldRAM.run code input t) (by simpa using start) (by simpa using agenda) cap (by simp) sample
  obtain ⟨k,z,packed,_,done,spent,space,read⟩ :=
    finish_run P detFinishAt archiveRank (Fintype.card F) H.card f parts m finish next.here next.live
      next.controls next.pool factors pos
  have allRun : FieldRAM.run code input (t+(n+k))=z := by
    apply run_of_deterministic_continuation
    rw [continuation_add,ran,PMF.pure_bind]
    exact packed.counted 0
  refine ⟨n+k,parts,?_⟩
  dsimp only
  rw [allRun]
  have total : (H.toList.map fun h => charge h.natDegree).sum =
        2*f.natDegree*(∑ p ∈ H,p.natDegree)+64*Nat.size (Fintype.card F)*(∑ p ∈ H,p.natDegree^2) := by
    rw [Finset.sum_map_toList]
    simp only [charge,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
    ring
  refine ⟨squarefree_list_nodup _ (factors.product.symm ▸ sf)
    (fun p hp => not_isUnit_of_natDegree_pos _ (factors.positive p hp).2),
    passResult_toFinset v H (fun p hp => (agenda.positive p (Finset.mem_toList.mpr hp)).1),
    done,?_,?_,?_⟩
  · rw [read]
    constructor <;> simp [packedOutput,List.map_map,Function.comp_def]
  · rw [spent]
    rw [total] at cost
    omega
  · have tailBound := poolBelowBudget factors
    have le : (128+parts.length)*(f.natDegree+1) ≤ (128+parts.length+1)*(f.natDegree+1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact space.trans (max_le next.space (le.trans tailBound))

end ANTLocal.Ch20.Berlekamp.B2Machine
