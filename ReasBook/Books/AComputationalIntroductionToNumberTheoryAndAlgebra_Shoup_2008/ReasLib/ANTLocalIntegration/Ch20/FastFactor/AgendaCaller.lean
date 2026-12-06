/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.AgendaRounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FastBandStep
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Agenda
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput CantorZassenhaus CompactFactor
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators

theorem compact_caller {F : Type*} [Field F] [Fintype F] (P : Program) (sites : AgendaSites P)
    (extra price : ℕ) (odd : Bool) (ok : validMode odd F) (f : F[X]) (k : ℕ)
    (hm : f.Monic) (sf : Squarefree f) (pos : 0<f.natDegree) (hk : 0<k)
    (each : ∀ p : F[X], Irreducible p → p∣f → p.natDegree=k) (scratch : List ℕ)
    (child : TrialReturns P odd extra price f k) :
    CountedRandomFieldRAM.LasVegasWithin P (callerInput k (Fintype.card F) f scratch)
      (factorSpec f k) ((multiplier odd*price)*f.natDegree^2) (161*(f.natDegree+1)+extra) := by
  classical
  let bound := (multiplier odd*price)*f.natDegree^2
  let room := 161*(f.natDegree+1)+extra
  let input := CantorZassenhaus.callerInput k (Fintype.card F) f scratch
  obtain ⟨T,H,stopped,climb,drift⟩ := makeRounds P (StateReady extra f k) (reserve extra price odd f k) progress
    (one_round_at P sites extra price odd ok f k sf pos hk each child)
  obtain ⟨entry,s,path,ctx,free⟩ := enter_caller_at P sites extra f k hm pos scratch
  have start : countedRandomRun P input entry=PMF.pure (s,0) := by
    rw [←countedPrefix_initial];exact path.counted 0
  have init : T.Ready (s,0) := by rw [H];exact .inr ⟨[],[f],ctx⟩
  have checked (z : State F × ℕ) (hz : T.Ready z) :
      z.1.fieldSpace ≤ input.fields.length+room ∧ (T.Done z → factorSpec f k (FieldRAM.readOutput z.1)) := by
    rw [H] at hz
    have enough : cap f+extra ≤ input.fields.length+room := by dsimp [cap,B,poolStart,room];omega
    rcases hz with ⟨halt,space,valid⟩|⟨_,_,active⟩
    · exact ⟨space.trans enough,fun _ => valid⟩
    · refine ⟨active.space.trans enough,?_⟩
      intro final
      have bad := (stopped z).mp final
      rw [active.live] at bad
      contradiction
  have initialFee : countedCost (s,0)+reserve extra price odd f k (s,0) ≤ (bound : ℝ≥0∞) := by
    have zero : countedCost (s,0)=0 := by simp [countedCost,totalFieldOperations,free]
    rw [zero,zero_add,reserve,activeWeight ctx]
    simp only [potential,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact_mod_cast (le_refl bound)
  have watch (z : State F × ℕ) (h : T.Ready z) : progress z ≤ countedCost z+(f.natDegree : ℝ≥0∞) := by
    rw [H] at h
    rcases h with ⟨hz,_,_⟩|⟨done,todo,active⟩
    · simp [progress,hz]
    · have enough : done.length ≤ f.natDegree :=
        (Nat.le_add_right _ _).trans (by simpa using active.agenda.slotCount)
      simp [progress,active.live,active.count]
      exact enough
  simpa only [input,bound,room,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    counted_lasVegas_of_rounds P input T stopped entry (s,0) init start
      (factorSpec f k) (bound : ℝ≥0∞) (ENNReal.natCast_ne_top _) room checked (reserve extra price odd f k)
      drift initialFee progress climb f.natDegree watch

end ANTLocal.Ch20.FastFactor.Agenda
end
