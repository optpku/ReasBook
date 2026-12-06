/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.AccountingSafe
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.GCongr

@[expose] public section
namespace ANTLocal.Ch20.EDFAccounting
open ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.Proposal.TrialAccounting
open scoped ENNReal

variable {S : Type*} {step : S → PMF S} (T : RoundTrace step)

/-- Each nonfinal iteration draws from a finite set of words. An observer
increment between nonfinal checkpoints bounds how long the loop can remain live. -/
structure RoundProgress (observer : S → ℝ≥0∞) : Prop where
  finite : ∀ s, T.Ready s → ¬ T.Done s → (T.draw s).support.Finite
  progress : ∀ s, T.Ready s → ¬ T.Done s → ∀ a ∈ (T.draw s).support,
    ¬ T.Done (T.next s a) → observer s+1 ≤ observer (T.next s a)

theorem RoundProgress.live_counted {observer : S → ℝ≥0∞}
    (D : RoundProgress T observer) (atPrefix : S → ℝ≥0∞)
    (covered : ∀ s, T.Ready s → ∀ fuel z, z ∈ (runPrefix step fuel s).support → observer s ≤ atPrefix z)
    (rounds : ℕ) (s : S) (ready : T.Ready s) :
    ∃ horizon : ℕ, ∀ fuel ≥ horizon, ∀ z ∈ (runPrefix step fuel s).support,
      ¬ T.Done z → observer s + (rounds:ℝ≥0∞) ≤ atPrefix z := by
  classical
  induction rounds generalizing s with
  | zero =>
    refine ⟨0,fun fuel _ z hit _ => ?_⟩
    simpa using covered s ready _ _ hit
  | succ n ih =>
    by_cases stopped : T.Done s
    · refine ⟨0,fun fuel _ z hit live => ?_⟩
      rw [prefix_absorb step fuel s (T.absorb s stopped)] at hit
      have eq : z=s := by simpa using hit
      exact False.elim (live (eq ▸ stopped))
    have each (a : T.Word s) (ha : a ∈ (T.draw s).support) :=
      ih (T.next s a) (T.nextReady s ready stopped a ha)
    choose cutoff sound using each
    let witnesses := (D.finite s ready stopped).toFinset
    let length (a : T.Word s) : ℕ := if ha : a ∈ (T.draw s).support then T.tailFuel s a+cutoff a ha else 0
    let budget := witnesses.sup length
    refine ⟨T.sampleFuel s+budget,fun fuel time z hit live => ?_⟩
    let more := fuel-T.sampleFuel s
    have split : fuel=T.sampleFuel s+more := by dsimp [more]; omega
    rw [split,T.sample_then ready stopped,PMF.mem_support_bind_iff] at hit
    obtain ⟨a,ha,hz⟩ := hit
    have member : a ∈ witnesses := by simpa [witnesses] using ha
    have aTime : T.tailFuel s a+cutoff a ha ≤ budget := by
      have h : length a ≤ budget := Finset.le_sup member
      simpa only [length,dif_pos ha] using h
    let rest := more - T.tailFuel s a
    have splitTail : more=T.tailFuel s a+rest := by dsimp [more,rest]; omega
    rw [splitTail,T.tail_then ready stopped ha] at hz
    have nextLive : ¬T.Done (T.next s a) := by
      intro nextStopped
      rw [prefix_absorb step rest _ (T.absorb _ nextStopped)] at hz
      have eq : z=T.next s a := by simpa using hz
      exact live (eq ▸ nextStopped)
    have enough : cutoff a ha ≤ rest := by dsimp [rest,more]; omega
    have progress := D.progress s ready stopped a ha nextLive
    have restBound := sound a ha rest enough z hz live
    calc
      observer s + (↑(n+1):ℝ≥0∞) = (observer s+1) + (n:ℝ≥0∞) := by
        rw [Nat.cast_add, Nat.cast_one]
        ac_rfl
      _ ≤ observer (T.next s a)+(n:ℝ≥0∞) := add_le_add progress le_rfl
      _ ≤ atPrefix z := restBound

noncomputable def doneMean (fuel : ℕ) (s : S) : ℝ≥0∞ := by
  classical
  exact mean (runPrefix step fuel s) (fun z => if T.Done z then 1 else 0)

noncomputable def aliveMean (fuel : ℕ) (s : S) : ℝ≥0∞ := by
  classical
  exact mean (runPrefix step fuel s) (fun z => if T.Done z then 0 else 1)

theorem aliveMean_add_doneMean (fuel : ℕ) (s : S) :
    aliveMean T fuel s + doneMean T fuel s = 1 := by
  classical
  rw [aliveMean,doneMean,←mean_add]
  have pt : (fun z => (if T.Done z then (0:ℝ≥0∞) else 1)+(if T.Done z then 1 else 0)) = fun _ => (1:ℝ≥0∞) := by
    funext z
    by_cases h : T.Done z <;> simp [h]
  rw [pt, mean_const]

theorem doneMean_le_one (fuel : ℕ) (s : S) : doneMean T fuel s ≤ 1 := by
  rw [← aliveMean_add_doneMean T fuel s]
  simpa using add_le_add_right (show (0:ℝ≥0∞) ≤ aliveMean T fuel s from bot_le) (doneMean T fuel s)

private theorem liveMean_times_eq (fuel : ℕ) (s : S) (n : ℝ≥0∞) :
    aliveMean T fuel s * n =
      mean (runPrefix step fuel s) (fun z => @ite _ (T.Done z) (Classical.propDecidable _) 0 n) := by
  classical
  unfold aliveMean mean
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro z
  by_cases h : T.Done z <;> simp [h]

/-- A finite bound on the observer's actual prefix expectations, together with
the deadline and progress certificates, implies almost-sure completion. -/
theorem RoundProgress.almost_sure {observer : S → ℝ≥0∞}
    (D : RoundProgress T observer) (atPrefix : S → ℝ≥0∞)
    (covered : ∀ s, T.Ready s → ∀ fuel z, z ∈ (runPrefix step fuel s).support → observer s ≤ atPrefix z)
    (s : S) (ready : T.Ready s) (B : ℝ≥0∞) (finite : B ≠ ⊤)
    (cap : ∀ fuel, mean (runPrefix step fuel s) atPrefix ≤ B) :
    (⨆ fuel : ℕ, doneMean T fuel s)=1 := by
  classical
  let stop := ⨆ fuel : ℕ, doneMean T fuel s
  change stop=1
  apply le_antisymm (iSup_le (fun n => doneMean_le_one T n s))
  by_contra! less
  let gap : ℝ≥0∞ := 1-stop
  have gapPos : gap ≠ 0 := (tsub_pos_of_lt less).ne'
  have lower (fuel : ℕ) : gap ≤ aliveMean T fuel s := by
    apply tsub_le_iff_right.mpr
    calc
      1 = aliveMean T fuel s + doneMean T fuel s := (aliveMean_add_doneMean T fuel s).symm
      _ ≤ aliveMean T fuel s + stop := by
        exact add_le_add le_rfl (le_iSup (fun n => doneMean T n s) fuel)
  have hmain (k : ℕ) : gap*(k:ℝ≥0∞) ≤ B := by
    obtain ⟨fuel, later⟩ := RoundProgress.live_counted T D atPrefix covered k s ready
    calc
      _ ≤ aliveMean T fuel s*(k:ℝ≥0∞) := mul_le_mul' (lower fuel) le_rfl
      _ = mean (runPrefix step fuel s) (fun z => if T.Done z then 0 else (k:ℝ≥0∞)) :=
        liveMean_times_eq T fuel s _
      _ ≤ mean (runPrefix step fuel s) atPrefix := by
        apply mean_mono_support
        intro z hz
        by_cases h : T.Done z
        · simp [h]
        · rw [if_neg h]
          calc
            (k:ℝ≥0∞) ≤ observer s+(k:ℝ≥0∞) := by
              simpa using add_le_add_right (show (0:ℝ≥0∞) ≤ observer s from bot_le) (k:ℝ≥0∞)
            _ ≤ atPrefix z := later fuel le_rfl z hz h
      _ ≤ B := cap fuel
  have topLe : (⨆ k : ℕ, gap*(k:ℝ≥0∞)) ≤ B := iSup_le hmain
  rw [← ENNReal.mul_iSup, ENNReal.iSup_natCast, ENNReal.mul_top gapPos] at topLe
  exact finite (top_le_iff.mp topLe)

end ANTLocal.Ch20.EDFAccounting
end
