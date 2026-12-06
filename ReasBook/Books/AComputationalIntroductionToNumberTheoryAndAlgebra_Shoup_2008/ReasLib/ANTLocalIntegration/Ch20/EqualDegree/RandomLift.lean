/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Shadow
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.FiniteMemory
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_2

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation ANTLocal.Computation.FieldRAM ANTLocal.Ch20.Proposal.RIP

private theorem stoppedIterate {F : Type*} [Ring F] (code : FieldRAM.Program)
    (s : State F) (halted : s.status ≠ .running) (n : ℕ) :
    (FieldRAM.step code)^[n] s=s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp [FieldRAM.step,halted]

/-- A deterministic segment that returns a live state cannot encounter a
uniform instruction. Its deterministic projection would halt there. Thus its
verified run lifts to the random tape with no charge for additional draws. -/
theorem advance_of_live_iterate {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : State F) (draws fuel : ℕ)
    (live : ((FieldRAM.step (RandomFieldRAM.deterministicCode code))^[fuel] s).status=.running) :
    advance code fuel (PMF.pure (s,draws)) =
      PMF.pure (((FieldRAM.step (RandomFieldRAM.deterministicCode code))^[fuel] s),draws) := by
  let det := RandomFieldRAM.deterministicCode code
  change ((FieldRAM.step det)^[fuel] s).status=.running at live
  change advance code fuel (PMF.pure (s,draws))=PMF.pure ((FieldRAM.step det)^[fuel] s,draws)
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have sLive : s.status=.running := by
      by_contra h
      rw [stoppedIterate det s h _] at live
      exact h live
    let u := FieldRAM.step det s
    rw [Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply] at live
    have uLive : u.status=.running := by
      by_contra h
      have eq := stoppedIterate det u h fuel
      change ((FieldRAM.step det)^[fuel] u).status=.running at live
      rw [eq] at live
      exact h live
    cases found : code[s.pc]? with
    | none =>
      have same : det[s.pc]?=none := by simp [det,RandomFieldRAM.deterministicCode,List.getElem?_map,found]
      have bad : u.status=.fault := by simp [u,FieldRAM.step,sLive,same]
      rw [bad] at uLive
      contradiction
    | some op =>
      cases op with
      | uniform addr =>
        have same : det[s.pc]?=some .halt := by
          simp [det,RandomFieldRAM.deterministicCode,List.getElem?_map,found]
        have stopped : u.status=.done := by simp [u,FieldRAM.step,sLive,same]
        rw [stopped] at uLive
        contradiction
      | deterministic op =>
        rw [Nat.add_comm fuel 1,advance_literal code s u draws fuel sLive found rfl]
        exact ih u live

/-- Locally reuse a deterministic tape proof after a sampled field
configuration. The artificial jump and the zero prior arithmetic total
are accounting devices in the proof only. -/
theorem advance_of_shadow {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : State F) (N draws fuel : ℕ)
    (safe : PositiveTape (RandomFieldRAM.deterministicCode code))
    (pc : 0<s.pc) (live : s.status=.running)
    (natZero : ∀ i, N ≤ i → s.naturals i=0)
    (fieldZero : ∀ i, s.fieldSpace ≤ i → s.fields i=0)
    (returns : (run (shadowTape (RandomFieldRAM.deterministicCode code) s.pc)
      (shadowInput s N) (1+fuel)).status=.running) :
    advance code fuel (PMF.pure (s,draws)) = PMF.pure
      (withPriorCharge s.fieldOps (run (shadowTape (RandomFieldRAM.deterministicCode code) s.pc)
        (shadowInput s N) (1+fuel)),draws) := by
  have adapter := shadow_from_state (RandomFieldRAM.deterministicCode code)
    s N fuel safe pc live natZero fieldZero
  have liveFinal : ((FieldRAM.step (RandomFieldRAM.deterministicCode code))^[fuel] s).status=.running := by
    rw [adapter]
    exact returns
  rw [advance_of_live_iterate _ _ _ _ liveFinal,adapter]

/-- Every supported counted continuation carries the finite-memory
invariant through both ordinary instructions and sampled field values. -/
theorem FiniteMemory.countedStep {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) {s z : State F × ℕ} (hs : FiniteMemory s.1)
    (hz : z∈(ANTLocal.Ch19.countedRandomStep code s).support) :
    FiniteMemory z.1 := by
  unfold ANTLocal.Ch19.countedRandomStep at hz
  obtain ⟨t,member,stayed⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  have same : t=z.1 := congrArg Prod.fst stayed
  rw [←same]
  exact hs.randomStep code member

theorem FiniteMemory.countedAdvance {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (fuel : ℕ) {p : PMF (State F × ℕ)}
    (hp : ∀ s∈p.support, FiniteMemory s.1)
    {z : State F × ℕ} (hz : z∈(advance code fuel p).support) :
    FiniteMemory z.1 := by
  induction fuel generalizing z with
  | zero => exact hp z hz
  | succ n ih =>
    rw [advance_succ] at hz
    obtain ⟨prev,hp,step⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact (ih hp).countedStep code step

/-- The finite-memory invariant supplies the finite list bound required by
the deterministic shadow evaluation of a counted subroutine. -/
theorem advance_of_live_shadow {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program) (s : State F) (draws : ℕ)
    (safe : PositiveTape (RandomFieldRAM.deterministicCode code))
    (memory : FiniteMemory s) (pc : 0<s.pc) (live : s.status=.running)
    (fuel : ℕ) (returnState : State F)
    (verified : ∀ N, (∀ i, N ≤ i → s.naturals i=0) →
      withPriorCharge s.fieldOps (run (shadowTape (RandomFieldRAM.deterministicCode code) s.pc)
        (shadowInput s N) (1+fuel))=returnState)
    (returnLive : returnState.status=.running) :
    advance code fuel (PMF.pure (s,draws))=PMF.pure (returnState,draws) := by
  obtain ⟨N,small⟩ := memory.naturals
  have ret := verified N small
  have live' : (run (shadowTape (RandomFieldRAM.deterministicCode code) s.pc)
      (shadowInput s N) (1+fuel)).status=.running := by
    exact (congrArg State.status ret).trans returnLive
  rw [advance_of_shadow code s N draws fuel safe pc live small memory.fields live',ret]

end ANTLocal.Ch20.EDFMachine
end
