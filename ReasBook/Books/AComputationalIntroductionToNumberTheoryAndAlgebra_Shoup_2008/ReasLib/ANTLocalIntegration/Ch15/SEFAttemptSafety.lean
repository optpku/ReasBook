/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRejectionBound
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCheckpoints
open ANTLocal.RandomIntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound)

def ForeverSafe (P:Program) (B:ℕ) (s:State):Prop:=
  ∀t,∀z∈(runSegment P s t).support,StoreBound B z.core.memory

/-- Unlike the endpoint law, this certificate retains every intermediate
sample and deterministic instruction, even in a rejected attempt. -/
structure SafeAttempt {X:Type*} {P:Program} {p:PMF X} {s:State} (a:Attempt P p s) (B:ℕ):Prop where
  sampling:∀t ≤ a.sampleTicks,∀z∈(runSegment P s t).support,StoreBound B z.core.memory
  walking:∀x∈p.support,∀t ≤ a.ticks x,∀z∈(runSegment P (a.draw x) t).support,StoreBound B z.core.memory

/-- A strictly shorter suffix suffices after a positive sampling prefix. -/
theorem attempt_safe_of_shorter {X:Type*} {P:Program} {p:PMF X} {s:State} {B:ℕ}
    (a:Attempt P p s) (sa:SafeAttempt a B) (t:ℕ)
    (later:∀k<t,∀x∈p.support,∀z∈(runSegment P (a.finish x) k).support,StoreBound B z.core.memory):
    ∀z∈(runSegment P s t).support,StoreBound B z.core.memory:=by
  intro z hit
  by_cases first:t≤a.sampleTicks
  · exact sa.sampling t first z hit
  · have step:=a.positive
    rw[show t=a.sampleTicks+(t-a.sampleTicks) by omega,SEFProposal.segments,a.sample]at hit
    obtain ⟨u,hu,huEnd⟩:=(PMF.mem_support_bind_iff ..).mp hit
    obtain ⟨x,hx,hxu⟩:=(PMF.mem_support_map_iff ..).mp hu
    subst u
    by_cases walk:t-a.sampleTicks≤a.ticks x
    · exact sa.walking x hx _ walk z huEnd
    · rw[show t-a.sampleTicks=a.ticks x+(t-a.sampleTicks-a.ticks x) by omega,
          SEFProposal.segments,a.walk,PMF.pure_bind]at huEnd
      exact later _ (by omega) x hx z huEnd

/-- Any number of retries and accepted checkpoints preserves a fixed
store bound. The induction is over actual fuel, not expected cost. -/
theorem checkpoints_safe (P:Program) (B:ℕ) (At:State→Prop)
    (X:State→Type*) (law:∀s,PMF (X s))
    (certify:∀s,At s→Attempt P (law s) s)
    (safe:∀s (hs:At s),SafeAttempt (certify s hs) B)
    (next:∀s (hs:At s) x,x∈(law s).support→
      At ((certify s hs).finish x) ∨ ForeverSafe P B ((certify s hs).finish x)):
    ∀s,At s→ForeverSafe P B s:=by
  have all (t:ℕ):∀s,At s→∀z∈(runSegment P s t).support,StoreBound B z.core.memory:=by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro s hs z hit
      let a:=certify s hs
      have sa:=safe s hs
      by_cases first:t ≤ a.sampleTicks
      · exact sa.sampling t first z hit
      · have step:=a.positive
        rw [show t=a.sampleTicks+(t-a.sampleTicks) by omega,SEFProposal.segments,a.sample]at hit
        obtain ⟨u,hu,huEnd⟩:=(PMF.mem_support_bind_iff ..).mp hit
        obtain ⟨x,hx,hxu⟩:=(PMF.mem_support_map_iff ..).mp hu
        subst u
        by_cases walk:t-a.sampleTicks ≤ a.ticks x
        · exact sa.walking x hx _ walk z huEnd
        · rw [show t-a.sampleTicks=a.ticks x+(t-a.sampleTicks-a.ticks x) by omega,
            SEFProposal.segments,a.walk,PMF.pure_bind]at huEnd
          rcases next s hs x hx with again|done
          · exact ih _ (by omega) _ again z huEnd
          · exact done _ z huEnd
  intro s hs t z hit
  exact all t s hs z hit
end ANTLocal.Ch15.SEFCheckpoints
end
