/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankCertified
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

theorem mean_mono_limit {X : Type*} (p : PMF X) (v : ℕ → X → ℝ≥0∞)
    (mono : ∀ x,Monotone (fun n => v n x)) :
    mean p (fun x => ⨆ n,v n x)=⨆ n,mean p (v n) := by
  unfold mean
  simp_rw [ENNReal.mul_iSup,ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm (ι:=ℕ)]
  congr 1
  funext S
  exact ENNReal.finsetSum_iSup_of_monotone (s:=S)
    (f:=fun x n => p x*v n x) (fun x a b h => mul_le_mul_right (mono x h) _)

noncomputable def continuationValue {F : Type*} [Field F] [Fintype F] (P : Program)
    (g : State F × ℕ → ℝ≥0∞) (s : State F × ℕ) :=
  ⨆ n,mean (continueCountedKernel P n s) g

theorem continuation_value_roll {F : Type*} [Field F] [Fintype F] (P : Program)
    {g : State F × ℕ → ℝ≥0∞} (mono : Observable (countedRandomStep P) g) (s : State F × ℕ) (k : ℕ) :
    continuationValue P g s=mean (continueCountedKernel P k s) (continuationValue P g) := by
  unfold continuationValue
  rw [mean_mono_limit _ (fun n s => mean (continueCountedKernel P n s) g) (fun s _ _ h=>mono.mean_prefix_mono s h)]
  simp_rw [←mean_bind,←continuation_add]
  apply le_antisymm <;> apply iSup_le
  · intro n
    exact (mono.mean_prefix_mono s (show n≤k+n by omega)).trans
      (le_iSup (fun j=>mean (continueCountedKernel P (k+j) s) g) n)
  · intro n
    exact le_iSup (fun n=>mean (continueCountedKernel P n s) g) _

/-- A point of the virtual/physical simulation before a subcall returns. -/
def CallReach {F : Type*} [Field F] [Fintype F] (body P : Program) (e r cap off : ℕ)
    (kn : ℕ→ℕ) (kf : ℕ→F) (s t : State F × ℕ) (n : ℕ) (a b : State F × ℕ) : Prop :=
  a∈(continueCountedKernel body n s).support ∧ b∈(continueCountedKernel P (4*n) t).support ∧
    BankPair e r cap off kn kf a b

section
variable {F : Type*} [Field F] [Fintype F] {body P : Program} {e r cap off : ℕ}
  {kn : ℕ→ℕ} {kf : ℕ→F} {s t : State F × ℕ}

theorem CallReach.next (loc : Placed P e (randomBank e r body))
    (safe : ∀ n a,a∈(continueCountedKernel body n s).support → a.1.status≠.fault)
    {n a b} (at_ : CallReach body P e r cap off kn kf s t n a b) (active : a.1.status=.running) :
    Coupled (CallReach body P e r cap off kn kf s t (n+1)) (countedRandomStep body a)
      (continueCountedKernel P 4 b) := by
  have vnext (v) (hv : v∈(countedRandomStep body a).support) :
      v∈(continueCountedKernel body (n+1) s).support := by
    rw [continuation_succ_right]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨a,at_.1,hv⟩
  have realnext (u) (hu : u∈(continueCountedKernel P 4 b).support) :
      u∈(continueCountedKernel P (4*(n+1)) t).support := by
    rw [Nat.mul_succ,continuation_add]
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b,at_.2.1,hu⟩
  exact (random_bank_step body P loc at_.2.2 active (fun a ha=>safe _ a (vnext a ha))).weaken
    (fun v hv u hu pair=>⟨vnext v hv,realnext u hu,pair⟩)

/-- Upper cost (or a forbidden-event indicator) through a genuinely random
continuation. The caller supplies bounds at returned machine states only. -/
theorem random_call_upper (loc : Placed P e (randomBank e r body))
    (safe : ∀ n a,a∈(continueCountedKernel body n s).support → a.1.status≠.fault)
    (f g : State F × ℕ → ℝ≥0∞)
    (live : ∀ n a b,CallReach body P e r cap off kn kf s t n a b → a.1.status=.running → g b≤f a)
    (ret : ∀ n a b,CallReach body P e r cap off kn kf s t n a b → a.1.status=.done →
      continuationValue P g b ≤ f a) (k : ℕ) {n a b} (at_ : CallReach body P e r cap off kn kf s t n a b) :
    mean (continueCountedKernel P (4*k) b) g ≤ mean (continueCountedKernel body k a) f := by
  induction k generalizing n a b with
  | zero =>
    change mean (PMF.pure _) g ≤ mean (PMF.pure _) f
    rw [mean_pure,mean_pure]
    cases st : a.1.status with
    | running => exact live n a b at_ st
    | done =>
      have zero := le_iSup (fun k=>mean (continueCountedKernel P k b) g) 0
      change mean (PMF.pure b) g ≤ _ at zero
      rw [mean_pure] at zero
      exact zero.trans (ret n a b at_ st)
    | fault => exact (safe _ _ at_.1 st).elim
  | succ k ih =>
    cases st : a.1.status with
    | running =>
      rw [show 4*(k+1)=4+4*k by omega,continuation_add P b 4 (4*k),continuation_succ_left body a k,mean_bind,mean_bind]
      exact (at_.next loc safe st).mean_le _ _ (fun _ _ _ _ reached=>ih reached)
    | done =>
      rw [show continueCountedKernel body (k+1) a=PMF.pure a from
        prefix_absorb _ _ _ (countedDone_absorb body a st),mean_pure]
      exact (le_iSup (fun k=>mean (continueCountedKernel P k b) g) _).trans (ret n a b at_ st)
    | fault => exact (safe _ _ at_.1 st).elim

/-- Termination of the source call transfers through any almost surely
terminating return handler, without imposing fixed times on either one. -/
theorem random_call_termination (loc : Placed P e (randomBank e r body))
    (safe : ∀ n a,a∈(continueCountedKernel body n s).support → a.1.status≠.fault)
    (ret : ∀ n a b,CallReach body P e r cap off kn kf s t n a b → a.1.status=.done →
      1 ≤ continuationValue P (statusValue .done) b)
    (k : ℕ) {n a b} (at_ : CallReach body P e r cap off kn kf s t n a b) :
    mean (continueCountedKernel body k a) (statusValue .done) ≤ continuationValue P (statusValue .done) b := by
  induction k generalizing n a b with
  | zero =>
    change mean (PMF.pure a) _ ≤ _
    rw [mean_pure]
    by_cases st : a.1.status=.done
    · simpa [statusValue,st] using ret _ _ _ at_ st
    · simp [statusValue,st]
  | succ k ih =>
    cases st : a.1.status with
    | running =>
      rw [continuation_succ_left,mean_bind,continuation_value_roll P (stopped_observable P .done (by decide)) b 4]
      exact (at_.next loc safe st).mean_ge _ _ (fun a b reached=>ih reached)
    | done =>
      rw [show continueCountedKernel body (k+1) a=PMF.pure a from
        prefix_absorb _ _ _ (countedDone_absorb body a st),mean_pure]
      simpa [statusValue,st] using ret _ _ _ at_ st
    | fault => exact (safe _ _ at_.1 st).elim
end
end ANTLocal.Ch20.Berlekamp.Handoff
