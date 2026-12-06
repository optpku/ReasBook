/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankContinuation
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

def GoodOutput {F : Type*} [Field F] (outer : FieldRAM.Output F→Prop) (cap : ℕ) (b : State F×ℕ) :=
  b.1.fieldSpace≤cap ∧ (b.1.status=.done → outer (FieldRAM.readOutput b.1))

private theorem good_back {F : Type*} [Field F] [Fintype F] (P : Program)
    {outer : FieldRAM.Output F→Prop} {cap : ℕ} {x y : State F×ℕ}
    (step : y∈(countedRandomStep P x).support) (next : GoodOutput outer cap y) : GoodOutput outer cap x := by
  refine ⟨(counted_step_resources P x y step).1.trans next.1,?_⟩
  intro stop
  rw [countedDone_absorb P x stop] at step
  obtain rfl : y=x := by simpa using step
  exact next.2 stop

/-- The complete Las Vegas contract at an arbitrary point in a physical
program. The cost and space bounds are absolute and include its history. -/
structure FromState {F : Type*} [Field F] [Fintype F] (P : Program) (t : State F×ℕ)
    (outer : FieldRAM.Output F→Prop) (B : ℝ≥0∞) (cap : ℕ) : Prop where
  terminate : 1≤continuationValue P (statusValue .done) t
  cost : continuationValue P countedCost t≤B
  safe : ∀ n z,z∈(continueCountedKernel P n t).support → GoodOutput outer cap z

theorem random_call_safe {F : Type*} [Field F] [Fintype F] {body P : Program} {e r cap off : ℕ}
    {kn : ℕ→ℕ} {kf : ℕ→F} {s t : State F×ℕ} (loc : Placed P e (randomBank e r body))
    (safe : ∀ n a,a∈(continueCountedKernel body n s).support → a.1.status≠.fault)
    (Good : State F×ℕ→Prop)
    (live : ∀ n a b,CallReach body P e r cap off kn kf s t n a b → a.1.status=.running → Good b)
    (ret : ∀ n a b,CallReach body P e r cap off kn kf s t n a b → a.1.status=.done →
      ∀ k v,v∈(continueCountedKernel P k b).support → Good v)
    (k : ℕ) {n a b} (at_ : CallReach body P e r cap off kn kf s t n a b) {v}
    (hit : v∈(continueCountedKernel P (4*k) b).support) : Good v := by
  induction k generalizing n a b with
  | zero =>
    change v∈(PMF.pure b).support at hit
    obtain rfl : v=b := by simpa using hit
    cases st : a.1.status with
    | running => exact live n a _ at_ st
    | done => exact ret n a _ at_ st 0 _ hit
    | fault => exact (safe _ _ at_.1 st).elim
  | succ k ih =>
    cases st : a.1.status with
    | running =>
      rw [show 4*(k+1)=4+4*k by omega,continuation_add P b 4 (4*k),PMF.mem_support_bind_iff] at hit
      obtain ⟨b',hb,rest⟩:=hit
      obtain ⟨a',_,next⟩:=(at_.next loc safe st).find_left hb
      exact ih next rest
    | done => exact ret _ _ _ at_ st _ _ hit
    | fault => exact (safe _ _ at_.1 st).elim

/-- Invoke a certified random child in the even bank, preserving all odd
archive cells, then run another certified, optionally random computation.
This rule applies repeatedly to a caller with a decreasing list of jobs. -/
theorem serial_random_call {F : Type*} [Field F] [Fintype F] (body P : Program)
    (I : FieldRAM.Input F) (inner outer : FieldRAM.Output F → Prop)
    (B extra : ℝ≥0∞) (work room base ret cap : ℕ) {kn : ℕ → ℕ} {kf : ℕ → F}
    (localValid : CountedRandomFieldRAM.LasVegasWithin body I inner B work)
    (loc : Placed P base (randomBank base ret body)) (t : State F) (draws : ℕ) (memory : FiniteMemory t)
    (enc : Banked base ret cap kn kf (withPriorCharge t.fieldOps (FieldRAM.initial I)) t)
    (roomBound : max cap (2*(I.fields.length+work)) ≤ room)
    (after : ∀ n v,v∈(countedRandomRun body I n).support → v.1.status=.done →
      inner (FieldRAM.readOutput v.1) →
      ∀ u,FiniteMemory u → (u,draws+v.2)∈(continueCountedKernel P (4*n) (t,draws)).support →
        Banked base ret cap kn kf (withPriorCharge t.fieldOps v.1) u →
        FromState P (u,draws+v.2) outer (countedCost (u,draws+v.2)+extra) room) :
    FromState P (t,draws) outer (countedCost (t,draws)+B+extra) room := by
  classical
  let sv:=charged t.fieldOps 0 (FieldRAM.initial I,0)
  let R:=CallReach body P base ret cap draws kn kf sv (t,draws)
  have start : R 0 sv (t,draws) :=
    ⟨by change sv∈(PMF.pure sv).support;simp,by change (t,draws)∈(PMF.pure (t,draws)).support;simp,enc,by simp [sv,charged]⟩
  have canon (n) : continueCountedKernel body n sv=(countedRandomRun body I n).map (charged t.fieldOps 0) := by
    dsimp only [sv];rw [counted_prefix_charged,←countedPrefix_initial];rfl
  have reached (n) (v) (hv : v∈(countedRandomRun body I n).support) :
      v.1∈(RandomFieldRAM.run body I n).support := by
    rw [←erase_counted_run body I n,PMF.support_map];exact ⟨v,hv,rfl⟩
  have safe n z (hz : z∈(continueCountedKernel body n sv).support) : z.1.status≠.fault := by
    rw [canon,PMF.support_map] at hz
    obtain ⟨v,hv,rfl⟩:=hz
    exact almost_sure_no_fault body I localValid.1.1 n v hv
  have tail n a b (link : R n a b) (done : a.1.status=.done) :
      FromState P b outer (countedCost b+extra) room := by
    obtain ⟨ha,hb,bank,hd⟩:=link
    rw [canon,PMF.support_map] at ha
    obtain ⟨v,hv,rfl⟩:=ha
    have mem : FiniteMemory b.1 := by
      apply FiniteMemory.countedAdvance P (4*n) (p:=PMF.pure (t,draws)) (z:=b)
      · intro u hu;have eq : u=(t,draws) := by simpa using hu
        exact eq ▸ memory
      · rw [advance_pure_eq_continuation];exact hb
    have d : b.2=draws+v.2 := by simpa [charged] using hd
    have physical : (b.1,draws+v.2)∈(continueCountedKernel P (4*n) (t,draws)).support := d ▸ hb
    have proof:=after n v hv done (localValid.1.2.1 n v.1 (reached n v hv) done) b.1 mem physical bank
    rwa [←d,Prod.eta] at proof
  have costPair n a b (link : R n a b) : countedCost b=countedCost a+draws := by
    obtain ⟨_,_,bank,hd⟩:=link
    change ((b.1.fieldOps+b.2:ℕ):ℝ≥0∞)=((a.1.fieldOps+a.2:ℕ):ℝ≥0∞)+draws
    exact_mod_cast (show b.1.fieldOps+b.2=(a.1.fieldOps+a.2)+draws by rw [bank.cost,hd];omega)
  refine ⟨?_,?_,?_⟩
  · rw [←localValid.1.1]
    apply iSup_le;intro n
    have almost:=random_call_termination loc safe (fun k a b h done => (tail k a b h done).terminate) n start
    rw [canon,mean_map] at almost
    rw [←done_mean]
    exact almost
  · apply iSup_le;intro n
    have localBound : mean (continueCountedKernel body n sv) countedCost≤t.fieldOps+B := by
      rw [canon,mean_map]
      have add (v : State F×ℕ) : countedCost (charged t.fieldOps 0 v)=t.fieldOps+countedCost v := by
        simp [charged,withPriorCharge,countedCost,totalFieldOperations,Nat.cast_add,add_comm,add_left_comm]
      simp_rw [add]
      rw [mean_add,mean_const]
      exact add_le_add_right ((le_iSup (fun j=>mean (countedRandomRun body I j) countedCost) n).trans localValid.2) _
    have main:=random_call_upper loc safe (fun a=>countedCost a+draws+extra) countedCost
      (fun k a b link _ => by rw [costPair k a b link];exact le_self_add)
      (fun k a b link done => (tail k a b link done).cost.trans_eq (by rw [costPair k a b link])) n start
    rw [mean_add,mean_add,mean_const,mean_const] at main
    have short := (countedCost_observable P).mean_prefix_mono (t,draws) (show n≤4*n by omega)
    change countedCost (t,draws)+B+extra ≥ _
    change ((t.fieldOps+draws:ℕ):ℝ≥0∞)+B+extra ≥ _
    rw [Nat.cast_add]
    have total:=add_le_add_left (add_le_add_left localBound (draws:ℝ≥0∞)) extra
    exact (short.trans main).trans (by simpa [add_assoc,add_left_comm,add_comm] using total)
  · intro n z hz
    have liveGood (k a b) (link : R k a b) (_ : a.1.status=.running) : GoodOutput outer room b := by
      obtain ⟨ha,_,bank,_⟩:=link
      rw [canon,PMF.support_map] at ha
      obtain ⟨v,hv,rfl⟩:=ha
      refine ⟨bank.space.trans ((max_le_max_left _ (Nat.mul_le_mul_left _ (localValid.1.2.2.2 k v.1 (reached k v hv)))).trans roomBound),?_⟩
      intro done;rw [bank.live] at done;contradiction
    obtain ⟨v,hv,run⟩:=extend_prefix (show n≤4*n by omega) hz
    have good:=random_call_safe loc safe (GoodOutput outer room) liveGood
      (fun k a b link done => (tail k a b link done).safe) n start hv
    exact safe_back_prefix _ (fun _ _ h=>good_back P h) _ run good
end ANTLocal.Ch20.Berlekamp.Handoff
