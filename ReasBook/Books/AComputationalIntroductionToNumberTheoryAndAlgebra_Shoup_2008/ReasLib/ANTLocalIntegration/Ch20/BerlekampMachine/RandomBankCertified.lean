/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Checkpoint
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankDeadline
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

private theorem entry_law {F : Type*} [Field F] [Fintype F] {P : Program} {I : FieldRAM.Input F}
    {s : State F} {n : ℕ} (run : DetPath P (FieldRAM.initial I) s n) :
    countedRandomRun P I n=PMF.pure (s,0) := by
  rw [←countedPrefix_initial]
  exact run.counted 0

/-- A genuine call/return rule. The fixed physical prefix supplies canonical
source input in the even bank; no independent random sample is introduced at
phase boundaries. The deterministically computed epilogue may depend on the
entire returned state and take any finite number of steps. -/
theorem certified_random_call_reachable {F : Type*} [Field F] [Fintype F] (body P : Program)
    (I J : FieldRAM.Input F) (inner outer : FieldRAM.Output F → Prop)
    (B : ℝ≥0∞) (work room extra base ret cap : ℕ) {kn : ℕ → ℕ} {kf : ℕ → F}
    (localValid : CountedRandomFieldRAM.LasVegasWithin body I inner B work)
    (loc : Placed P base (randomBank base ret body)) {t : State F} {entry : ℕ}
    (before : DetPath P (FieldRAM.initial J) t entry)
    (enc : Banked base ret cap kn kf (withPriorCharge t.fieldOps (FieldRAM.initial I)) t)
    (roomBound : max cap (2*(I.fields.length+work)) ≤ J.fields.length+room)
    (after : ∀ n v,v∈(countedRandomRun body I n).support → v.1.status=.done →
      inner (FieldRAM.readOutput v.1) →
      ∀ (u : State F),FiniteMemory u → (u,v.2)∈(countedRandomRun P J (entry+4*n)).support →
        Banked base ret cap kn kf (withPriorCharge t.fieldOps v.1) u →
       EndPath P outer (v.1.fieldOps+t.fieldOps+extra) (J.fields.length+room) u) :
    CountedRandomFieldRAM.LasVegasWithin P J outer (t.fieldOps+B+extra) room := by
  classical
  let entryV:=charged t.fieldOps 0 (FieldRAM.initial I,0)
  let vlaw (n : ℕ):=continueCountedKernel body n entryV
  let rlaw (n : ℕ):=continueCountedKernel P (4*n) (t,0)
  let Good (b : State F × ℕ) := b.1.fieldSpace≤J.fields.length+room ∧
    (b.1.status=.done → outer (FieldRAM.readOutput b.1))
  have canon (n) : vlaw n=(countedRandomRun body I n).map (charged t.fieldOps 0) := by
    dsimp only [vlaw,entryV]
    rw [counted_prefix_charged,←countedPrefix_initial];rfl
  have reached (n) (v) (hv : v∈(countedRandomRun body I n).support) :
      v.1∈(RandomFieldRAM.run body I n).support := by
    rw [←erase_counted_run body I n,PMF.support_map];exact ⟨v,hv,rfl⟩
  have virtualSafe n z (hz : z∈(vlaw n).support) : z.1.status≠.fault := by
    rw [canon,PMF.support_map] at hz
    obtain ⟨v,hv,rfl⟩:=hz
    exact almost_sure_no_fault body I localValid.1.1 n v hv
  have cert (n) : Coupled (StageRel P outer base ret cap 0 extra (J.fields.length+room) kn kf) (vlaw n) (rlaw n) := by
    apply composite_prefix_reachable body P outer entryV (t,0) loc rfl ⟨enc,rfl⟩ virtualSafe _ n
    intro j a ha done b hphys pair
    change a∈(vlaw j).support at ha
    rw [canon,PMF.support_map] at ha
    obtain ⟨v,hv,rfl⟩:=ha
    have kept : FiniteMemory t := finite_after_path before (FiniteMemory.initial _)
    have hm : FiniteMemory b.1 := by
      apply FiniteMemory.countedAdvance P (4*j) (p:=PMF.pure (t,0)) (z:=b)
      · intro u hu; have eq : u=(t,0) := by simpa using hu
        exact eq ▸ kept
      · rw [advance_pure_eq_continuation];exact hphys
    have fullRun : countedRandomRun P J (entry+4*j)=continueCountedKernel P (4*j) (t,0) :=
      advance_after_entry P J entry _ (entry_law before) _
    have draws : b.2=v.2 := by simpa [charged] using pair.2
    have real : (b.1,v.2)∈(countedRandomRun P J (entry+4*j)).support := by
      rw [fullRun,←draws];exact hphys
    exact after j v hv done (localValid.1.2.1 j v.1 (reached j v hv) done) b.1 hm real pair.1
  have full (n) : countedRandomRun P J (entry+n)=continueCountedKernel P n (t,0) :=
    advance_after_entry P J entry _ (entry_law before) n
  have virtualCharge n : mean (vlaw n) countedCost ≤ t.fieldOps+B := by
    rw [canon,mean_map]
    have add (v : State F × ℕ) : countedCost (charged t.fieldOps 0 v)=t.fieldOps+countedCost v := by
      simp [charged,countedCost,totalFieldOperations,withPriorCharge,Nat.cast_add];ac_rfl
    simp only [add]
    rw [mean_add,mean_const]
    exact add_le_add_right ((le_iSup (fun j ↦ mean (countedRandomRun body I j) countedCost) n).trans localValid.2) _
  have charge (n) : mean (rlaw n) countedCost ≤ t.fieldOps+B+extra := by
    calc
      _ ≤ mean (vlaw n) (fun a ↦ countedCost a + extra) := by
        apply (cert n).mean_le
        intro a _ b _ h
        change ((b.1.fieldOps+b.2:ℕ):ℝ≥0∞) ≤ ((a.1.fieldOps+a.2:ℕ):ℝ≥0∞)+extra
        rcases h with ⟨_,bank,draws⟩|⟨_,draws,tail⟩
        · exact_mod_cast (show b.1.fieldOps+b.2≤a.1.fieldOps+a.2+extra by rw [bank.cost,draws];omega)
        · have bound := tail.bounds.1
          exact_mod_cast (show b.1.fieldOps+b.2≤a.1.fieldOps+a.2+extra by omega)
      _ ≤ _ := by rw [mean_add,mean_const];exact add_le_add_left (virtualCharge n) _
  have atMacro (n) (b) (hb : b∈(rlaw n).support) : Good b := by
    obtain ⟨a,ha,rel⟩:=(cert n).find_left hb
    rcases rel with ⟨_,bank,_⟩|⟨_,_,tail⟩
    · rw [canon,PMF.support_map] at ha
      obtain ⟨v,hv,rfl⟩:=ha
      have bound : v.1.fieldSpace≤I.fields.length+work:=localValid.1.2.2.2 _ _ (reached n _ hv)
      exact ⟨bank.space.trans ((max_le_max_left _ (Nat.mul_le_mul_left 2 bound)).trans roomBound),
        fun h ↦ False.elim (FieldRAM.Status.noConfusion (bank.live.symm.trans h))⟩
    · exact tail.bounds.2
  have good (n) (b) (hb : b∈(countedRandomRun P J n).support) : Good b := by
    rw [←countedPrefix_initial] at hb
    obtain ⟨v,hv,run⟩:=extend_prefix (show n≤entry+4*n by omega) hb
    rw [countedPrefix_initial,full] at hv
    apply safe_back_prefix Good _ _ run (atMacro n v hv)
    intro x y step next
    refine ⟨(counted_step_resources P x y step).1.trans next.1,?_⟩
    intro stop
    have absorb : countedRandomStep P x=PMF.pure x := by
      rcases x with ⟨a,k⟩;change a.status=.done at stop
      simp [countedRandomStep,RandomFieldRAM.step,stop,PMF.pure_map]
    rw [absorb] at step
    obtain rfl : y=x := by simpa using step
    exact next.2 stop
  have counted : CountedRandomFieldRAM.expectedOperations P J≤t.fieldOps+B+extra := by
    apply iSup_le;intro n
    have le := (countedCost_observable (F:=F) P).mean_prefix_mono (FieldRAM.initial J,0) (show n≤entry+4*n by omega)
    rw [countedPrefix_initial,countedPrefix_initial,full] at le
    exact le.trans (charge n)
  have almost : (⨆ n,RandomFieldRAM.doneProbability P J n)=1 := by
    apply le_antisymm
    · apply iSup_le;intro n
      rw [←done_mean,←mean_const (countedRandomRun P J n) (1:ℝ≥0∞)]
      apply mean_mono_support;intro a _;simp [statusValue];split_ifs <;> simp
    · rw [←localValid.1.1]
      apply iSup_le;intro n
      have source : mean (vlaw n) (statusValue .done)=RandomFieldRAM.doneProbability body I n := by
        rw [canon,mean_map,←done_mean]
        rfl
      obtain ⟨N,le⟩:=deadline_mass P (t,0) (4*n) (vlaw n) outer (cert n)
      rw [source] at le
      apply le.trans
      rw [←full,done_mean]
      exact le_iSup _ _
  refine ⟨⟨almost,?_,(expectedFieldOps_le_counted P J).trans counted,?_⟩,counted⟩
  · intro n z hz stop
    rw [←erase_counted_run P J n,PMF.support_map] at hz
    obtain ⟨v,hv,rfl⟩:=hz
    exact (good n v hv).2 stop
  · intro n z hz
    rw [←erase_counted_run P J n,PMF.support_map] at hz
    obtain ⟨v,hv,rfl⟩:=hz
    exact (good n v hv).1

theorem certified_random_call {F : Type*} [Field F] [Fintype F] (body P : Program)
    (I J : FieldRAM.Input F) (inner outer : FieldRAM.Output F → Prop)
    (B : ℝ≥0∞) (work room extra base ret cap : ℕ) {kn : ℕ → ℕ} {kf : ℕ → F}
    (localValid : CountedRandomFieldRAM.LasVegasWithin body I inner B work)
    (loc : Placed P base (randomBank base ret body)) {t : State F} {entry : ℕ}
    (before : DetPath P (FieldRAM.initial J) t entry)
    (enc : Banked base ret cap kn kf (withPriorCharge t.fieldOps (FieldRAM.initial I)) t)
    (roomBound : max cap (2*(I.fields.length+work)) ≤ J.fields.length+room)
    (after : ∀ n v,v∈(countedRandomRun body I n).support → v.1.status=.done →
      inner (FieldRAM.readOutput v.1) →
      ∀ u,Banked base ret cap kn kf (withPriorCharge t.fieldOps v.1) u →
       EndPath P outer (v.1.fieldOps+t.fieldOps+extra) (J.fields.length+room) u) :
    CountedRandomFieldRAM.LasVegasWithin P J outer (t.fieldOps+B+extra) room :=
  certified_random_call_reachable body P I J inner outer B work room extra base ret cap localValid loc before enc roomBound
    (fun n v hv done ok u _ _ h ↦ after n v hv done ok u h)

end ANTLocal.Ch20.Berlekamp.Handoff
