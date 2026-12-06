/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Rounds
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators

/-- Each mode has a fixed finite tape for all inputs. Compact EDF is Las Vegas,
counts every uniform field draw, and has a deterministic linear upper bound on
all intermediate field addresses, including the dense result. -/
theorem compact_edf_caller (odd : Bool) {F : Type*} [Field F] [Fintype F] (ok : validMode odd F)
    (f : F[X]) (k : ℕ) (hm : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hk : 0 < k)
    (each : ∀ p : F[X], Irreducible p → p∣f → p.natDegree=k) (scratch : List ℕ) :
    CountedRandomFieldRAM.LasVegasWithin (tape odd) (CantorZassenhaus.callerInput k (Fintype.card F) f scratch)
      (factorSpec f k) (846*k*f.natDegree^2*Nat.size (Fintype.card F)) (161*(f.natDegree+1)) := by
  classical
  let bound := 846*k*f.natDegree^2*Nat.size (Fintype.card F)
  let room := 161*(f.natDegree+1)
  let input := CantorZassenhaus.callerInput k (Fintype.card F) f scratch
  obtain ⟨T,H,stopped,climb,drift⟩ := makeRounds (tape odd) (Ready f k) (credit odd f k) progress
    (one_round odd ok f k sf pos hk each)
  obtain ⟨entry,s,path,ctx,free⟩ := enter_caller odd f k hm pos scratch
  have start : countedRandomRun (tape odd) input entry=PMF.pure (s,0) := by
    rw [←countedPrefix_initial];exact path.counted 0
  have init : T.Ready (s,0) := by rw [H];exact .inr ⟨[],[f],ctx⟩
  have checked (z : State F × ℕ) (hz : T.Ready z) :
      z.1.fieldSpace ≤ input.fields.length+room ∧ (T.Done z → factorSpec f k (FieldRAM.readOutput z.1)) := by
    rw [H] at hz
    have enough : cap f ≤ input.fields.length+room := by dsimp [cap,B,poolStart,room];omega
    rcases hz with ⟨halt,space,valid⟩|⟨_,_,active⟩
    · exact ⟨space.trans enough,fun _ => valid⟩
    · refine ⟨active.space.trans enough,?_⟩
      intro final
      have bad := (stopped z).mp final
      rw [active.live] at bad
      contradiction
  have initialFee : countedCost (s,0)+credit odd f k (s,0) ≤ (bound : ℝ≥0∞) := by
    have zero : countedCost (s,0)=0 := by simp [countedCost,totalFieldOperations,free]
    rw [zero,zero_add,credit,active_weight ctx]
    simp only [potential,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have nat : multiplier odd*rate odd k (Fintype.card F)*f.natDegree^2 ≤ bound := by
      dsimp [bound,rate,multiplier]
      cases odd <;> simp <;> nlinarith only [Nat.zero_le (k*Nat.size (Fintype.card F)*f.natDegree^2)]
    exact_mod_cast nat
  have watch (z : State F × ℕ) (h : T.Ready z) : progress z ≤ countedCost z+(f.natDegree : ℝ≥0∞) := by
    rw [H] at h
    rcases h with ⟨hz,_,_⟩|⟨done,todo,active⟩
    · simp [progress,hz]
    · have enough : done.length ≤ f.natDegree :=
        (Nat.le_add_right _ _).trans (by simpa using active.agenda.slotCount)
      simp [progress,active.live,active.count]
      exact enough
  simpa only [input,bound,room,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    counted_lasVegas_of_rounds (tape odd) input T stopped entry (s,0) init start
      (factorSpec f k) (bound : ℝ≥0∞) (ENNReal.natCast_ne_top _) room checked (credit odd f k)
      drift initialFee progress climb f.natDegree watch

theorem compact_edf (odd : Bool) {F : Type*} [Field F] [Fintype F] (ok : validMode odd F)
    (f : F[X]) (k : ℕ) (hm : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (hk : 0 < k)
    (each : ∀ p : F[X], Irreducible p → p∣f → p.natDegree=k) :
    CountedRandomFieldRAM.LasVegasWithin (tape odd) (polynomialInput [k,Fintype.card F] [f])
      (factorSpec f k) (846*k*f.natDegree^2*Nat.size (Fintype.card F)) (161*(f.natDegree+1)) := by
  simpa only [caller_nil] using compact_edf_caller odd ok f k hm sf pos hk each []

end ANTLocal.Ch20.CompactFactor
end
