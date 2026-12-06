/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposal
import Mathlib.Tactic

/-! Checkpoint laws for variable-length deterministic tails in a random
RAM. These let each smooth trial keep its early exits without padding. -/
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators
namespace ANTLocal.Ch15.SEFCheckpoints
open ANTLocal.RandomIntRAM
attribute [local instance] Classical.propDecidable

def mean {X : Type*} (p : PMF X) (f : X → ℝ≥0∞) := ∑' x, p x * f x

theorem mean_pure {X : Type*} (x : X) (f : X → ℝ≥0∞) : mean (PMF.pure x) f=f x := by
  classical
  simp only [mean,PMF.pure_apply,ite_mul,one_mul,zero_mul,tsum_ite_eq]

theorem mean_bind {X Y : Type*} (p : PMF X) (k : X → PMF Y) (f : Y → ℝ≥0∞) :
    mean (p.bind k) f=mean p (fun x=>mean (k x) f) := by
  unfold mean
  simp_rw [PMF.bind_apply,← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  simp_rw [mul_assoc,ENNReal.tsum_mul_left]

theorem mean_map {X Y : Type*} (p : PMF X) (k : X → Y) (f : Y → ℝ≥0∞) :
    mean (p.map k) f=mean p (fun x=>f (k x)) := by
  rw [← PMF.bind_pure_comp,mean_bind];simp only [Function.comp_apply,mean_pure]

theorem mean_mono {X : Type*} (p : PMF X) {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    mean p f ≤ mean p g := ENNReal.tsum_le_tsum (fun x=>mul_le_mul_right (h x) _)

private theorem sum_sup {X : Type*} (A : Finset X) (v : ℕ → X → ℝ≥0∞) (mono : ∀ x, Monotone (fun n => v n x)) :
    (∑ x ∈ A, ⨆ n, v n x)=⨆ n,∑ x ∈ A, v n x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert x S off ih =>
    simp only [Finset.sum_insert off,ih]
    exact ENNReal.iSup_add_iSup_of_monotone (mono x) (fun i j h => Finset.sum_le_sum (fun k _=>mono k h))

theorem mean_sup {X : Type*} (p : PMF X) (v : ℕ → X → ℝ≥0∞) (mono : ∀ x, Monotone (fun n=>v n x)) :
    mean p (fun x=>⨆ n,v n x)=⨆ n,mean p (v n) := by
  unfold mean
  simp_rw [ENNReal.mul_iSup,ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm (ι:=ℕ)]
  congr 1
  funext S
  exact sum_sup S (fun n x => p x * v n x) (fun x i j h => mul_le_mul_right (mono x h) _)

def potential (P : Program) (f : State → ℝ≥0∞) (s : State) :=
  ⨆ n,mean (runSegment P s n) f

def Progressing (P : Program) (f : State → ℝ≥0∞) :=
  ∀ s, f s ≤ mean (step P noOracles s) f

theorem increasing (P : Program) {f : State → ℝ≥0∞} (progress : Progressing P f) (s : State) :
    Monotone (fun n=>mean (runSegment P s n) f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [runSegment,mean_bind]
  exact mean_mono _ progress

/-- The eventual value at an arbitrary live configuration is invariant
under any finite checkpoint, with no condition on its continuation. -/
theorem roll (P : Program) {f : State → ℝ≥0∞} (progress : Progressing P f) (s : State) (k : ℕ) :
    potential P f s = mean (runSegment P s k) (potential P f) := by
  unfold potential
  rw [mean_sup _ (fun n s=>mean (runSegment P s n) f) (increasing P progress)]
  simp_rw [← mean_bind,← SEFProposal.segments]
  apply le_antisymm <;> apply iSup_le
  · intro n
    exact ((increasing P progress s) (show n≤k+n by omega)).trans (le_iSup (fun j=>mean (runSegment P s (k+j)) f) n)
  · intro n;exact le_iSup (fun n=>mean (runSegment P s n) f) _

theorem output_progress (P : Program) (spec : List ℤ → Prop) : Progressing P (outputWeight spec) := by
  intro s
  by_cases running : s.status=.running
  · simp [outputWeight,running]
  · rw [show step P noOracles s=PMF.pure s by simp [step,running],mean_pure]

theorem outcome_from_input (P : Program) (input : List ℤ) (spec : List ℤ → Prop) :
    potential P (outputWeight spec) (initial input)=outcomeProbability P noOracles input spec := by
  have init (n : ℕ) : runSegment P (initial input) n=run P noOracles input n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [runSegment,run,ih]
  simp only [potential,init,mean,outcomeProbability,outputWeight,mul_ite,mul_one,mul_zero]

/-- First draw from p. Each branch then executes its own deterministic
number of instructions before the next checkpoint. -/
theorem variable_checkpoint {X : Type*} (P : Program) {f : State → ℝ≥0∞} (progress : Progressing P f)
    (s : State) (k : ℕ) (p : PMF X) (draw finish : X → State) (ticks : X → ℕ)
    (sample : runSegment P s k=p.map draw)
    (walk : ∀ x, runSegment P (draw x) (ticks x)=PMF.pure (finish x)) :
    potential P f s = mean p (fun x=>potential P f (finish x)) := by
  rw [roll P progress s k,sample,mean_map]
  congr 1
  funext x
  rw [roll P progress (draw x) (ticks x),walk,mean_pure]

end ANTLocal.Ch15.SEFCheckpoints
