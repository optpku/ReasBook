/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPCycle
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPActualRounds

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch19 ANTLocal.Ch20.Proposal ANTLocal.Ch20.EDFAccounting
open ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.EqualDegreeOutput
open scoped ENNReal
namespace ANTLocal.Ch18.MPReal
variable {F : Type*} [Field F] [Fintype F]

open scoped Classical in
theorem complete_round (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (dm : dimensions ell M) (hn : sequenceMinpoly (F:=F) seq ≠ 0)
    (hb : (sequenceMinpoly (F:=F) seq).natDegree ≤ M)
    (ind : LinearIndependent F (fun i : Fin (sequenceMinpoly (F:=F) seq).natDegree => seq i.val))
    (x : State F × ℕ) (ready : reachable ell M seq x) (live : x.1.status ≠ .done) :
    Nonempty (MPProcess.ActualRound seq fullTape (reachable ell M seq) (decode ell M) (512*M*ell) x) := by
  classical
  rcases x with ⟨s,dc⟩
  obtain ⟨g,ctx,gm,gd,branch⟩ := ready
  obtain ⟨pc,lv⟩ : s.pc=64 ∧ s.status=.running := by
    rcases branch with ongoing|finished
    · exact ongoing
    · exact False.elim (live finished.1)
  have tails (v : Fin ell → F) := sample_tail full_sites full_safe ell M seq g s dc dm hn hb ind ctx gm gd pc lv v
  choose ticks y path nextReady decoded fee using tails
  have dg : g.natDegree ≤ min M ell :=
    (natDegree_le_of_dvd gd hn).trans (MPProcess.usable_degree_bound seq hb ind).1
  refine ⟨⟨3+(4*ell+3),(fun v => (sampled M s v,dc+ell)),ticks,
    (fun v => (y v,dc+ell)),by omega,?_,?_,nextReady,?_,?_,?_,?_⟩⟩
  · simpa only [advance_pure_eq_continuation] using
      sample_law fullTape ell M s dc full_sites.first.sample pc lv ctx.ports
  · intro v;exact (path v).counted (dc+ell)
  · simp [decode,lv]
  · rw [decoded_law ell M seq g s dc lv ctx]
    congr 1
    funext v
    exact decoded v
  · intro v
    simp only [countedCost,totalFieldOperations,←Nat.cast_add]
    exact_mod_cast (show (y v).fieldOps+(dc+ell) ≤ (s.fieldOps+dc)+(512*M*ell) by have := fee v;omega)
  · intro v
    have hit : (y v,dc+ell) ∈ (runPrefix (countedRandomStep fullTape) (ticks v) (sampled M s v,dc+ell)).support := by
      rw [runPrefix_eq_continuation,(path v).counted]
      simp
    have monotone := (countedCost_observable (F:=F) fullTape).prefix (ticks v) hit
    obtain ⟨_,_,_,_,_,_,_,sampleCost,_⟩ := sample_properties ell M s seq g v lv ctx.ports ctx.matrix ctx.poly dg dm ctx.limit
    have low : countedCost (s,dc)+1 ≤ countedCost (sampled M s v,dc+ell) := by
      simp only [countedCost,totalFieldOperations]
      norm_cast
      exact_mod_cast (show s.fieldOps+dc+1 ≤ (sampled M s v).fieldOps+(dc+ell) by rw [sampleCost];have := dm.cols;omega)
    exact low.trans monotone

/-- The single fixed tape realizes the source's complete random projection
algorithm on the original dense book input, with arbitrary positive M and ell. -/
theorem fullTape_correct (ell M : ℕ) (seq : ℕ → Fin ell → F)
    (epos : 0 < ell) (mpos : 0 < M) (hn : sequenceMinpoly (F:=F) seq ≠ 0)
    (hb : (sequenceMinpoly (F:=F) seq).natDegree ≤ M)
    (ind : LinearIndependent F (fun i : Fin (sequenceMinpoly (F:=F) seq).natDegree => seq i.val)) :
    RandomFieldRAM.LasVegasWithin fullTape (bookInput ell M seq)
      (outputSpec (sequenceMinpoly (F:=F) seq)) (4096*M*ell) (4096*M*ell) := by
  classical
  let dm:=dims ell M epos mpos
  obtain ⟨n,s,path,pc,live,ports,degree,mat,poly,zero,space⟩ :=
    init_ready fullTape ell M seq dm full_sites.boot full_sites.setup
  have ctx : roundData s ell M seq 1 := by
    refine ⟨ports,by simpa using degree,mat,poly,space,path_memory path (FiniteMemory.initial _),?_⟩
    intro j hj
    rw [deep_regs path full_safe hj]
    simp only [FieldRAM.initial,bookInput]
    rw [List.getElem?_eq_none (by change 3 ≤ j;omega)]
    rfl
  have ready : reachable ell M seq (s,0) :=
    ⟨1,ctx,monic_one,one_dvd _,Or.inl ⟨pc,live⟩⟩
  have enter : countedRandomRun fullTape (bookInput ell M seq) n=PMF.pure (s,0) := by
    rw [←countedPrefix_initial]
    exact path.counted 0
  have initial : decode ell M (s,0)=⟨1,false⟩ := by
    have pol:=decode_polynomial ell M seq 1 s 0 ctx
    have stopped : (decode ell M (s,0)).stopped=false := by simp [decode,live]
    cases eq : decode ell M (s,0) with
    | mk p b => simp_all
  have check (z : State F × ℕ) (hz : reachable ell M seq z) :
      z.1.fieldSpace ≤ (bookInput ell M seq).fields.length+4096*M*ell ∧
      (z.1.status=.done → outputSpec (sequenceMinpoly (F:=F) seq) (FieldRAM.readOutput z.1)) := by
    obtain ⟨g,c,gm,gd,branches⟩ := hz
    refine ⟨c.limit.trans ?_,?_⟩
    · rw [input_length]
      unfold capacity span
      have pos:=Nat.mul_pos mpos epos
      nlinarith
    · intro doneNow
      rcases branches with running|finished
      · have h:=running.2;rw [doneNow] at h;cases h
      · exact finished.2.2
  have all := MPProcess.actual_rounds_bound seq hn ind fullTape (bookInput ell M seq)
    (reachable ell M seq) (decode ell M) (512*M*ell)
    (complete_round ell M seq dm hn hb ind) n (s,0) ready enter initial
    (outputSpec (sequenceMinpoly (F:=F) seq)) (4096*M*ell) check
  obtain ⟨halt,out,cost,space⟩ := all.1
  refine ⟨halt,out,cost.trans ?_,space⟩
  have initialCost:countedCost (s,0)=0 := by simp [countedCost,totalFieldOperations,zero]
  rw [initialCost,zero_add]
  have bound : 3*(512*M*ell) ≤ 4096*M*ell := by nlinarith [Nat.zero_le (M*ell)]
  exact_mod_cast bound

end ANTLocal.Ch18.MPReal
end
