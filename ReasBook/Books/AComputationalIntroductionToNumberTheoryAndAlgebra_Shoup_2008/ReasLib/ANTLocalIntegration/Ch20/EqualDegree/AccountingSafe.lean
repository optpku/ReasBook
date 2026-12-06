/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_2
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch20.EDFAccounting

open ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal

/-- Physical steps of one split or output-handling round. A ready state may
sample a coefficient word whose length depends on the current degree. -/
structure RoundTrace {S : Type*} (step : S → PMF S) where
  Ready : S → Prop
  Done : S → Prop
  Word : S → Type*
  draw : ∀ s, PMF (Word s)
  sampleFuel : S → ℕ
  sampled : (s : S) → Word s → S
  tailFuel : (s : S) → Word s → ℕ
  next : (s : S) → Word s → S
  progress : ∀ s, Ready s → ¬ Done s → 0 < sampleFuel s
  sampleLaw : ∀ s, Ready s → ¬ Done s →
    runPrefix step (sampleFuel s) s = (draw s).map (sampled s)
  tailLaw : ∀ s, Ready s → ¬ Done s → ∀ a ∈ (draw s).support,
    runPrefix step (tailFuel s a) (sampled s a) = PMF.pure (next s a)
  nextReady : ∀ s, Ready s → ¬ Done s → ∀ a ∈ (draw s).support, Ready (next s a)
  absorb : ∀ s, Done s → step s = PMF.pure s

variable {S : Type*} {step : S → PMF S} (T : RoundTrace step)

theorem RoundTrace.sample_then {s : S} (ready : T.Ready s) (active : ¬ T.Done s)
    (fuel : ℕ) :
    runPrefix step (T.sampleFuel s+fuel) s =
      (T.draw s).bind (fun a => runPrefix step fuel (T.sampled s a)) := by
  rw [prefix_add, T.sampleLaw s ready active, PMF.bind_map]
  rfl

theorem RoundTrace.tail_then {s : S} (ready : T.Ready s) (active : ¬ T.Done s)
    {a : T.Word s} (word : a ∈ (T.draw s).support) (fuel : ℕ) :
    runPrefix step (T.tailFuel s a+fuel) (T.sampled s a) =
      runPrefix step fuel (T.next s a) := by
  rw [prefix_add,T.tailLaw s ready active a word,PMF.pure_bind]

/-- An observer is monotone along every actual instruction, including the
branches of random field-element draws. -/
def Observable (step : S → PMF S) (cost : S → ℝ≥0∞) : Prop :=
  ∀ s z, z ∈ (step s).support → cost s ≤ cost z

theorem Observable.prefix {cost : S → ℝ≥0∞} (mono : Observable step cost)
    {s z : S} (fuel : ℕ) (hz : z ∈ (runPrefix step fuel s).support) : cost s ≤ cost z := by
  induction fuel generalizing z with
  | zero =>
    rw [prefix_zero] at hz
    have eq : z=s := by simpa using hz
    exact eq ▸ le_rfl
  | succ n ih =>
    rw [prefix_succ,PMF.mem_support_bind_iff] at hz
    obtain ⟨v,hv,hz⟩ := hz
    exact (ih hv).trans (mono v z hz)

theorem Observable.mean_prefix_mono {cost : S → ℝ≥0∞} (mono : Observable step cost)
    (s : S) {fuel longer : ℕ} (h : fuel ≤ longer) :
    mean (runPrefix step fuel s) cost ≤ mean (runPrefix step longer s) cost := by
  rw [show longer=fuel+(longer-fuel) by omega, prefix_add,mean_bind]
  apply mean_mono_support
  intro z _
  rw [← mean_const (runPrefix step (longer-fuel) z) (cost z)]
  exact mean_mono_support _ (fun t ht => mono.prefix _ ht)

/-- Potential drift at completed rounds bounds every actual finite prefix.
In particular, fuel may stop in a sample, an arithmetic tail, or a later round. -/
theorem RoundTrace.mean_bound (cost potential : S → ℝ≥0∞) (mono : Observable step cost)
    (drift : ∀ s, T.Ready s → ¬ T.Done s →
      mean (T.draw s) (fun a => cost (T.next s a)+potential (T.next s a)) ≤
        cost s+potential s)
    (fuel : ℕ) (s : S) (ready : T.Ready s) :
    mean (runPrefix step fuel s) cost ≤ cost s+potential s := by
  classical
  induction fuel using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases stopped : T.Done s
    · rw [prefix_absorb step n s (T.absorb s stopped),mean_pure]
      exact le_self_add
    by_cases early : n < T.sampleFuel s
    · apply (mono.mean_prefix_mono s early.le).trans
      rw [T.sampleLaw s ready stopped,mean_map]
      apply (mean_mono_support _ ?_).trans (drift s ready stopped)
      intro a ha
      have hit : T.next s a ∈ (runPrefix step (T.tailFuel s a) (T.sampled s a)).support := by
        rw [T.tailLaw s ready stopped a ha]
        simp
      exact (mono.prefix _ hit).trans le_self_add
    · let more := n-T.sampleFuel s
      have split : n=T.sampleFuel s+more := by dsimp [more];omega
      have smaller : more < n := by have pos := T.progress s ready stopped; dsimp [more]; omega
      rw [split,T.sample_then ready stopped,mean_bind]
      apply (mean_mono_support _ ?_).trans (drift s ready stopped)
      intro a ha
      by_cases finish : T.tailFuel s a ≤ more
      · let left := more-T.tailFuel s a
        have h : more=T.tailFuel s a+left := by dsimp [left];omega
        have lt : left < n := by dsimp [left];omega
        rw [h,T.tail_then ready stopped ha]
        exact ih left lt _ (T.nextReady s ready stopped a ha)
      · apply (mono.mean_prefix_mono (T.sampled s a) (by omega : more ≤ T.tailFuel s a)).trans
        rw [T.tailLaw s ready stopped a ha,mean_pure]
        exact le_self_add

/-- A property inherited along one forward step is inherited along any
finite continuation in the support. -/
theorem safe_back_prefix (Good : S → Prop)
    (back : ∀ s z, z ∈ (step s).support → Good z → Good s)
    {s z : S} (fuel : ℕ) (hit : z ∈ (runPrefix step fuel s).support) (safe : Good z) :
    Good s := by
  induction fuel generalizing z with
  | zero =>
    rw [prefix_zero] at hit
    have eq : z=s := by simpa using hit
    exact eq ▸ safe
  | succ n ih =>
    rw [prefix_succ,PMF.mem_support_bind_iff] at hit
    obtain ⟨v,hv,hz⟩ := hit
    exact ih hv (back v z hz safe)

/-- A partial physical trace extends to some supported trace of every
longer finite length. -/
theorem extend_prefix {s z : S} {short long : ℕ}
    (le : short ≤ long) (hit : z ∈ (runPrefix step short s).support) :
    ∃ y, y ∈ (runPrefix step long s).support ∧
      y ∈ (runPrefix step (long-short) z).support := by
  obtain ⟨x,hx⟩ := (runPrefix step (long-short) z).support_nonempty
  refine ⟨x,?_,hx⟩
  rw [show long=short+(long-short) by omega,prefix_add,PMF.mem_support_bind_iff]
  exact ⟨z,hit,hx⟩

/-- Ready checkpoints suffice to certify every intermediate space and output
observation when this observation is hereditary backwards along the tape. -/
theorem RoundTrace.safe_prefix (Good : S → Prop)
    (back : ∀ s z, z ∈ (step s).support → Good z → Good s)
    (checkpoint : ∀ s, T.Ready s → Good s)
    (fuel : ℕ) (s : S) (ready : T.Ready s) :
    ∀ z ∈ (runPrefix step fuel s).support, Good z := by
  induction fuel using Nat.strong_induction_on generalizing s with
  | h n ih =>
    intro z hz
    by_cases done : T.Done s
    · rw [prefix_absorb step n s (T.absorb s done)] at hz
      have eq : z=s := by simpa using hz
      exact eq ▸ checkpoint s ready
    have sampleSafe (a : T.Word s) (ha : a ∈ (T.draw s).support) :
        Good (T.sampled s a) := by
      apply safe_back_prefix Good back (z:= T.next s a) (T.tailFuel s a)
      · rw [T.tailLaw s ready done a ha]
        simp
      · exact checkpoint _ (T.nextReady s ready done a ha)
    by_cases early : n < T.sampleFuel s
    · obtain ⟨y,hy,ext⟩ := extend_prefix early.le hz
      rw [T.sampleLaw s ready done, PMF.mem_support_map_iff] at hy
      obtain ⟨a,ha,rfl⟩ := hy
      exact safe_back_prefix Good back _ ext (sampleSafe a ha)
    · let rest := n-T.sampleFuel s
      have split : n=T.sampleFuel s+rest := by dsimp [rest];omega
      have restLt : rest < n := by have pos := T.progress s ready done; dsimp [rest];omega
      rw [split,T.sample_then ready done,PMF.mem_support_bind_iff] at hz
      obtain ⟨a,ha,hz⟩ := hz
      by_cases inTail : rest < T.tailFuel s a
      · obtain ⟨y,hy,ext⟩ := extend_prefix inTail.le hz
        rw [T.tailLaw s ready done a ha] at hy
        have eq : y=T.next s a := by simpa using hy
        exact safe_back_prefix Good back _ ext (eq ▸ checkpoint _ (T.nextReady s ready done a ha))
      · have splitTail : rest=T.tailFuel s a+(rest-T.tailFuel s a) := by omega
        rw [splitTail,T.tail_then ready done ha] at hz
        exact ih _ (by omega : rest-T.tailFuel s a < n) _ (T.nextReady s ready done a ha) _ hz

end ANTLocal.Ch20.EDFAccounting
end
