/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Assemble
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Det

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RejectionLoop ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.EDFAccounting
open scoped ENNReal

universe u

variable {F : Type u} [Field F] [Fintype F]

theorem runPrefix_eq_continuation (P : Program) (n : ℕ) (s : State F × ℕ) :
    runPrefix (countedRandomStep P) n s=continueCountedKernel P n s := rfl

theorem advance_pure_eq_continuation (P : Program) (n : ℕ) (s : State F × ℕ) :
    RIP.advance P n (PMF.pure s)=continueCountedKernel P n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RIP.advance_succ,ih,continuation_succ_right]

theorem continuation_add (P : Program) (s : State F × ℕ) (a b : ℕ) :
    continueCountedKernel P (a+b) s =
      (continueCountedKernel P a s).bind (continueCountedKernel P b) :=
  prefix_add (countedRandomStep P) a b s

/-- A checked physical round can choose its sample width and deterministic
suffix length from the current machine checkpoint. -/
structure EDFRound (P : Program) (Ready : State F × ℕ → Prop)
    (energy observer : State F × ℕ → ℝ≥0∞) (s : State F × ℕ) where
  Word : Type u
  distribution : PMF Word
  finite : distribution.support.Finite
  sampleTicks : ℕ
  atSample : Word → State F × ℕ
  tailTicks : Word → ℕ
  next : Word → State F × ℕ
  positive : 0 < sampleTicks
  sampleLaw : continueCountedKernel P sampleTicks s = distribution.map atSample
  tailLaw : ∀ a ∈ distribution.support, continueCountedKernel P (tailTicks a) (atSample a)=PMF.pure (next a)
  nextReady : ∀ a ∈ distribution.support, Ready (next a)
  progress : ∀ a ∈ distribution.support, (next a).1.status≠.done → observer s+1≤observer (next a)
  drift : mean distribution (fun a => countedCost (next a)+energy (next a)) ≤ countedCost s+energy s

noncomputable def makeRounds (P : Program) (Ready : State F × ℕ → Prop)
    (energy observer : State F × ℕ → ℝ≥0∞)
    (certify : ∀ z, Ready z → z.1.status≠.done → Nonempty (EDFRound P Ready energy observer z)) :
    ∃ T : RoundTrace.{u,u} (countedRandomStep (F:=F) P),
      T.Ready=Ready ∧ (∀ z, T.Done z ↔ z.1.status=.done) ∧
      RoundProgress T observer ∧
      (∀ z, T.Ready z → ¬T.Done z →
        mean (T.draw z) (fun a => countedCost (T.next z a)+energy (T.next z a)) ≤ countedCost z+energy z) := by
  classical
  let active (s : State F × ℕ) := Ready s ∧ s.1.status≠.done
  let R (s : State F × ℕ) (h : active s) := Classical.choice (certify s h.1 h.2)
  let W (s : State F × ℕ) : Type u := if h : active s then (R s h).Word else PUnit
  let chooseAt (s : State F × ℕ) (h : active s) : W s = (R s h).Word := dif_pos h
  let defaultAt (s : State F × ℕ) (h : ¬active s) : W s = PUnit := dif_neg h
  let draw (s : State F × ℕ) : PMF (W s) := if h : active s then
    (R s h).distribution.map (cast (chooseAt s h).symm)
    else PMF.pure (cast (defaultAt s h).symm PUnit.unit)
  let sampleFuel (s : State F × ℕ) := if h : active s then (R s h).sampleTicks else 0
  let sampled (s : State F × ℕ) (a : W s) := if h : active s then
    (R s h).atSample (cast (chooseAt s h) a) else s
  let tailFuel (s : State F × ℕ) (a : W s) := if h : active s then
    (R s h).tailTicks (cast (chooseAt s h) a) else 0
  let next (s : State F × ℕ) (a : W s) := if h : active s then
    (R s h).next (cast (chooseAt s h) a) else s
  have inSupport (s : State F × ℕ) (h : active s) (a : W s)
      (ha : a ∈ (draw s).support) :
      cast (chooseAt s h) a ∈ (R s h).distribution.support := by
    dsimp [draw] at ha
    rw [dif_pos h,PMF.support_map] at ha
    obtain ⟨b,hb,same⟩ := ha
    rw [←same,cast_cast]
    exact hb
  let T : RoundTrace (countedRandomStep (F:=F) P) :=
    ⟨Ready,fun z => z.1.status=.done,W,draw,sampleFuel,sampled,tailFuel,next,?_,?_,?_,?_,?_⟩
  · refine ⟨T,rfl,fun _ => Iff.rfl,⟨?_,?_⟩,?_⟩
    · intro z ok live
      change (draw z).support.Finite
      have h : active z := ⟨ok,live⟩
      rw [show draw z = _ from dif_pos h,PMF.support_map]
      exact (R z h).finite.image _
    · intro z ok live a aok nlive
      have h : active z := ⟨ok,live⟩
      change observer z+1≤observer (next z a)
      change (next z a).1.status≠.done at nlive
      dsimp [next] at nlive ⊢
      rw [dif_pos h] at nlive ⊢
      exact (R z h).progress _ (inSupport z h a aok) nlive
    · intro z ok live
      have h : active z := ⟨ok,live⟩
      change mean (draw z) (fun a => countedCost (next z a)+energy (next z a)) ≤ _
      dsimp [draw]
      rw [dif_pos h,mean_map]
      simp only [next,dif_pos h,cast_cast]
      exact (R z h).drift
  · intro z ok live
    have h : active z := ⟨ok,live⟩
    simpa only [sampleFuel,dif_pos h] using (R z h).positive
  · intro z ok live
    have h : active z := ⟨ok,live⟩
    simp only [runPrefix_eq_continuation,sampleFuel,draw,sampled,dif_pos h,PMF.map_comp]
    rw [(R z h).sampleLaw]
    congr 1
    funext a
    change (R z h).atSample a=(R z h).atSample (cast (chooseAt z h) (cast (chooseAt z h).symm a))
    rw [cast_cast]
    rfl
  · intro z ok live a aok
    have h : active z := ⟨ok,live⟩
    simpa only [runPrefix_eq_continuation,tailFuel,sampled,next,dif_pos h]
      using (R z h).tailLaw _ (inSupport z h a aok)
  · intro z ok live a aok
    have h : active z := ⟨ok,live⟩
    simpa only [next,dif_pos h] using (R z h).nextReady _ (inSupport z h a aok)
  · intro z done
    exact countedDone_absorb P z done

end ANTLocal.Ch20.EDFMachine
end
