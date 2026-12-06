/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankSerial
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

theorem FromState.before {F : Type*} [Field F] [Fintype F] {P : Program} {a b : State F}
    {outer : FieldRAM.Output F→Prop} {k draws room : ℕ} {B : ℝ≥0∞} (path : DetPath P a b k)
    (after : FromState P (b,draws) outer B room) : FromState P (a,draws) outer B room := by
  have equal (g : State F×ℕ→ℝ≥0∞) (obs : Observable (countedRandomStep P) g) :
      continuationValue P g (a,draws)=continuationValue P g (b,draws) := by
    rw [continuation_value_roll P obs _ k,path.counted,mean_pure]
  refine ⟨(equal _ (stopped_observable P .done (by decide))).symm ▸ after.terminate,
    (equal _ (countedCost_observable P)).symm ▸ after.cost,?_⟩
  intro n z hz
  obtain ⟨v,hv,suffix⟩:=extend_prefix (show n≤k+n by omega) hz
  change v∈(continueCountedKernel P (k+n) (a,draws)).support at hv
  rw [continuation_add,path.counted,PMF.pure_bind] at hv
  exact safe_back_prefix _ (fun x y h hy => by
    refine ⟨(counted_step_resources P x y h).1.trans hy.1,?_⟩
    intro stop
    rw [countedDone_absorb P x stop,PMF.mem_support_pure_iff] at h
    subst y
    exact hy.2 stop) _ suffix (after.safe n v hv)

theorem FromState.at_halt {F : Type*} [Field F] [Fintype F] {P : Program} {a : State F×ℕ}
    {outer : FieldRAM.Output F→Prop} {room : ℕ} (done : a.1.status=.done) (fit : a.1.fieldSpace≤room)
    (out : outer (FieldRAM.readOutput a.1)) : FromState P a outer (countedCost a) room := by
  have stable (n) : continueCountedKernel P n a=PMF.pure a := prefix_absorb _ _ _ (countedDone_absorb P a done)
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (le_iSup (fun n=>mean (continueCountedKernel P n a) (statusValue .done)) 0)
    rw [stable,mean_pure]
    simp [statusValue,done]
  · apply iSup_le;intro n;rw [stable,mean_pure]
  · intro n z hz;rw [stable,PMF.mem_support_pure_iff] at hz;subst z;exact ⟨fit,fun _=>out⟩

theorem FromState.public_input {F : Type*} [Field F] [Fintype F] {P : Program} {I : FieldRAM.Input F}
    {outer : FieldRAM.Output F→Prop} {B : ℝ≥0∞} {room : ℕ}
    (result : FromState P (FieldRAM.initial I,0) outer B (I.fields.length+room)) :
    CountedRandomFieldRAM.LasVegasWithin P I outer B room := by
  have canon (n) : continueCountedKernel P n (FieldRAM.initial I,0)=countedRandomRun P I n := countedPrefix_initial P I n
  have count : CountedRandomFieldRAM.expectedOperations P I ≤ B := by
    change (⨆ n,mean (countedRandomRun P I n) countedCost) ≤ B
    simpa only [continuationValue,canon] using result.cost
  have almost : (⨆ n,RandomFieldRAM.doneProbability P I n)=1 := by
    apply le_antisymm
    · apply iSup_le;intro n
      rw [←done_mean,←mean_const (countedRandomRun P I n) (1:ℝ≥0∞)]
      apply mean_mono_support
      intro z _;simp [statusValue];split_ifs <;> simp
    · simpa only [continuationValue,canon,done_mean] using result.terminate
  have ok (n) (z : State F) (hz : z∈(RandomFieldRAM.run P I n).support) : z.fieldSpace≤I.fields.length+room ∧
      (z.status=.done → outer (FieldRAM.readOutput z)) := by
    rw [←erase_counted_run P I n,PMF.support_map] at hz
    obtain ⟨u,hu,rfl⟩:=hz
    apply result.safe n u
    rwa [canon]
  exact ⟨⟨almost,fun n z hz => (ok n z hz).2,(expectedFieldOps_le_counted P I).trans count,
    fun n z hz => (ok n z hz).1⟩,count⟩

end ANTLocal.Ch20.Berlekamp.Handoff
