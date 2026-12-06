/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankStop
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

def statusValue {F : Type*} (tag : FieldRAM.Status) (z : State F × ℕ) : ℝ≥0∞ :=
  if z.1.status=tag then 1 else 0

theorem stopped_observable {F : Type*} [Field F] [Fintype F] (P : Program) (tag : FieldRAM.Status)
    (nonlive : tag≠.running) : Observable (countedRandomStep (F:=F) P) (statusValue tag) := by
  rintro ⟨a,k⟩ b hb
  unfold statusValue
  by_cases hit : a.status=tag
  · have away : a.status≠.running := hit ▸ nonlive
    have law : countedRandomStep P (a,k)=PMF.pure (a,k) := by
      simp [countedRandomStep,RandomFieldRAM.step,away,PMF.pure_map]
    rw [law] at hb
    have same : b=(a,k) := by simpa using hb
    rw [same]
  · simp [hit]

theorem done_mean {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F) (n : ℕ) :
    mean (countedRandomRun P I n) (statusValue .done) = RandomFieldRAM.doneProbability P I n := by
  classical
  rw [RandomFieldRAM.doneProbability,←erase_counted_run P I n]
  have h := mean_map (countedRandomRun P I n) Prod.fst (fun z ↦ if z.status=.done then (1:ℝ≥0∞) else 0)
  change mean (countedRandomRun P I n) _ = _
  rw [show mean (countedRandomRun P I n) (statusValue .done)=
      mean ((countedRandomRun P I n).map Prod.fst) (fun z ↦ if z.status=.done then (1:ℝ≥0∞) else 0) from h.symm]
  unfold mean
  apply tsum_congr
  intro z
  by_cases yes : z.status=.done <;> simp [yes]

theorem almost_sure_no_fault {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F)
    (stop : (⨆ n,RandomFieldRAM.doneProbability P I n)=1) :
    ∀ n z,z∈(countedRandomRun P I n).support → z.1.status≠.fault := by
  classical
  let law := countedRandomRun P I
  have mono (tag) (h : tag≠FieldRAM.Status.running) {i j : ℕ} (le : i≤j) :
      mean (law i) (statusValue tag)≤mean (law j) (statusValue tag) := by
    simpa only [countedPrefix_initial] using
      (stopped_observable P tag h).mean_prefix_mono (FieldRAM.initial I,0) le
  have total (n : ℕ) : mean (law n) (statusValue .fault)+mean (law n) (statusValue .done)≤1 := by
    rw [←mean_add,←mean_const (law n) (1:ℝ≥0∞)]
    apply mean_mono_support
    intro a _
    cases h : a.1.status <;> simp [statusValue,h]
  intro n z hz bad
  have all (j : ℕ) : mean (law n) (statusValue .fault)+RandomFieldRAM.doneProbability P I j ≤ 1 := by
    rw [←done_mean];exact (add_le_add
      (mono .fault (by decide) (le_max_left n j)) (mono .done (by decide) (le_max_right n j))).trans (total _)
  have sum := iSup_le all
  rw [←ENNReal.add_iSup,stop] at sum
  have massZero : mean (law n) (statusValue .fault)=0 := by
    apply le_antisymm _ zero_le'
    apply (ENNReal.add_le_add_iff_right (by norm_num : (1:ℝ≥0∞)≠⊤)).mp
    simpa using sum
  have le : law n z ≤ mean (law n) (statusValue .fault) := by
    simpa only [mean,statusValue,bad,if_true,mul_one] using
      (ENNReal.le_tsum (f:=fun a ↦ law n a*statusValue .fault a) z)
  exact (PMF.mem_support_iff _ _).mp hz (le_zero_iff.mp (le.trans_eq massZero))

end ANTLocal.Ch20.Berlekamp.Handoff
