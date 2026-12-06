/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Deadline

@[expose] public section
namespace ANTLocal.Ch20.EDFAccounting
open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal

variable {F : Type*} [Field F] [Fintype F]

theorem countedPrefix_initial (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (fuel : ℕ) :
    runPrefix (countedRandomStep code) fuel (FieldRAM.initial input,0) = countedRandomRun code input fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [prefix_succ,ih,countedRandomRun]

theorem advance_after_entry (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (entry : ℕ) (s : FieldRAM.State F × ℕ)
    (enter : countedRandomRun code input entry = PMF.pure s) (fuel : ℕ) :
    countedRandomRun code input (entry+fuel) = runPrefix (countedRandomStep code) fuel s := by
  rw [←countedPrefix_initial,prefix_add,countedPrefix_initial,enter,PMF.pure_bind]

abbrev countedCost (s : FieldRAM.State F × ℕ) : ℝ≥0∞ := (totalFieldOperations s : ℝ≥0∞)

theorem countedCost_observable (code : RandomFieldRAM.Program) :
    Observable (countedRandomStep (F := F) code) countedCost := by
  intro s z hz
  exact_mod_cast (counted_step_resources code s z hz).2

theorem doneMean_after_entry
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (T : RoundTrace (countedRandomStep (F := F) code))
    (done : ∀ s, T.Done s ↔ s.1.status=.done)
    (entry : ℕ) (s : FieldRAM.State F × ℕ)
    (enter : countedRandomRun code input entry = PMF.pure s) (fuel : ℕ) :
    doneMean T fuel s = RandomFieldRAM.doneProbability code input (entry+fuel) := by
  classical
  rw [doneMean,←advance_after_entry code input entry s enter fuel,RandomFieldRAM.doneProbability,
    ←erase_counted_run code input]
  have equal := mean_map (countedRandomRun code input (entry+fuel))
      Prod.fst (fun z => if z.status=.done then (1:ℝ≥0∞) else 0)
  calc
    _ = mean (countedRandomRun code input (entry+fuel)) (fun z => if z.1.status=.done then 1 else 0) := by
      congr 1
      funext z
      by_cases h : z.1.status=.done
      · simp [h,(done z).mpr h]
      · simp [h, (done z).not.mpr h]
    _ = mean ((countedRandomRun code input (entry+fuel)).map Prod.fst)
          (fun z => if z.status=.done then 1 else 0) := equal.symm
    _ = _ := by
      unfold mean
      apply tsum_congr
      intro z
      by_cases yes : z.status=.done <;> simp [yes]

set_option maxHeartbeats 1500000 in
/-- Turns an actual rounded instruction trace into both EDF cost formulations.
The same checked physical tape, stopping event, and outputs serve both. -/
theorem counted_lasVegas_of_rounds
    (code : RandomFieldRAM.Program) (input : FieldRAM.Input F)
    (T : RoundTrace (countedRandomStep (F := F) code))
    (done : ∀ s, T.Done s ↔ s.1.status=.done)
    (entry : ℕ) (s : FieldRAM.State F × ℕ) (ready : T.Ready s)
    (enter : countedRandomRun code input entry = PMF.pure s)
    (spec : FieldRAM.Output F → Prop) (B : ℝ≥0∞) (finite : B≠⊤) (space : ℕ)
    (checkpoint : ∀ z, T.Ready z → z.1.fieldSpace ≤ input.fields.length+space ∧
      (T.Done z → spec (FieldRAM.readOutput z.1)))
    (potential : FieldRAM.State F × ℕ → ℝ≥0∞)
    (drift : ∀ z, T.Ready z → ¬T.Done z →
      mean (T.draw z) (fun a => countedCost (T.next z a)+potential (T.next z a)) ≤
        countedCost z+potential z)
    (initialBudget : countedCost s+potential s ≤ B)
    (observer : FieldRAM.State F × ℕ → ℝ≥0∞)
    (progress : RoundProgress T observer)
    (extra : ℕ) (observerBound : ∀ z, T.Ready z → observer z ≤ countedCost z+(extra:ℝ≥0∞)) :
    CountedRandomFieldRAM.LasVegasWithin code input spec B space := by
  classical
  have mono := countedCost_observable (F := F) code
  have costs (fuel : ℕ) : mean (runPrefix (countedRandomStep code) fuel s) countedCost ≤ B :=
    (T.mean_bound countedCost potential mono drift fuel s ready).trans initialBudget
  let Good (z : FieldRAM.State F × ℕ) :=
    z.1.fieldSpace ≤ input.fields.length+space ∧ (T.Done z → spec (FieldRAM.readOutput z.1))
  have back (z y : FieldRAM.State F × ℕ) (hit : y ∈ (countedRandomStep code z).support)
      (passed : Good y) : Good z := by
    refine ⟨(counted_step_resources code z y hit).1.trans passed.1,?_⟩
    intro dz
    rw [T.absorb z dz] at hit
    have eq : y=z := by simpa using hit
    subst y
    exact passed.2 dz
  have safeRound (fuel : ℕ) :
      ∀ z ∈ (runPrefix (countedRandomStep code) fuel s).support, Good z :=
    T.safe_prefix Good back checkpoint fuel s ready
  have cover (z : FieldRAM.State F × ℕ) (ok : T.Ready z) (n : ℕ)
      (y : FieldRAM.State F × ℕ) (hit : y ∈ (runPrefix (countedRandomStep code) n z).support) :
      observer z ≤ countedCost y+(extra:ℝ≥0∞) :=
    (observerBound z ok).trans (by gcongr; exact mono.prefix n hit)
  have observerCosts (fuel : ℕ) :
      mean (runPrefix (countedRandomStep code) fuel s)
        (fun z => countedCost z+(extra:ℝ≥0∞)) ≤ B+(extra:ℝ≥0∞) := by
    rw [mean_add,mean_const]
    gcongr
    exact costs fuel
  have doneNow := RoundProgress.almost_sure T progress (fun z => countedCost z+(extra:ℝ≥0∞)) cover s ready
    (B+(extra:ℝ≥0∞)) (ENNReal.add_ne_top.mpr ⟨finite,ENNReal.natCast_ne_top _⟩) observerCosts
  have doneWhole : (⨆ n : ℕ, RandomFieldRAM.doneProbability code input n)=1 := by
    apply le_antisymm
    · apply iSup_le
      intro fuel
      unfold RandomFieldRAM.doneProbability
      calc
        _ ≤ ∑' z, RandomFieldRAM.run code input fuel z := ENNReal.tsum_le_tsum fun _ => by split_ifs <;> simp
        _ = _ := (RandomFieldRAM.run code input fuel).tsum_coe
    · rw [←doneNow]
      apply iSup_le
      intro fuel
      rw [doneMean_after_entry code input T done entry s enter fuel]
      exact le_iSup (fun n => RandomFieldRAM.doneProbability code input n) (entry+fuel)
  have runningCost (fuel : ℕ) : mean (countedRandomRun code input fuel) countedCost ≤ B := by
    by_cases old : fuel < entry
    · rw [←countedPrefix_initial]
      apply ((mono.mean_prefix_mono (FieldRAM.initial input,0) old.le)).trans
      rw [countedPrefix_initial,enter,mean_pure]
      exact (show countedCost s ≤ countedCost s+potential s by simp).trans initialBudget
    · rw [show fuel=entry+(fuel-entry) by omega,advance_after_entry code input entry s enter]
      exact costs _
  have boundedCount : CountedRandomFieldRAM.expectedOperations code input ≤ B :=
    iSup_le runningCost
  have runningSafe (fuel : ℕ) :
      ∀ z ∈ (countedRandomRun code input fuel).support, Good z := by
    intro z hit
    by_cases old : fuel < entry
    · rw [←countedPrefix_initial] at hit
      obtain ⟨y,hy,ext⟩ := extend_prefix old.le hit
      rw [countedPrefix_initial,enter] at hy
      have e : y=s := by simpa using hy
      exact safe_back_prefix Good back _ ext (e ▸ checkpoint s ready)
    · rw [show fuel=entry+(fuel-entry) by omega,advance_after_entry code input entry s enter] at hit
      exact safeRound _ z hit
  refine ⟨⟨doneWhole,?_,(expectedFieldOps_le_counted code input).trans boundedCount,?_⟩,boundedCount⟩
  · intro fuel z hz hzDone
    rw [←erase_counted_run code input fuel,PMF.mem_support_map_iff] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact (runningSafe fuel y hy).2 ((done y).mpr hzDone)
  · intro fuel z hz
    rw [←erase_counted_run code input fuel,PMF.mem_support_map_iff] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact (runningSafe fuel y hy).1

end ANTLocal.Ch20.EDFAccounting
end
