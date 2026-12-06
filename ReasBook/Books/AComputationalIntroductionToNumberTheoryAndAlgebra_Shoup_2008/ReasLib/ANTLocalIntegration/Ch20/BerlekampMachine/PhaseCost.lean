/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.PhaseProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Refined
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial UniqueFactorizationMonoid ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.EDFMachine ANTLocal.Ch20.Berlekamp.Machine ANTLocal.Ch20.Berlekamp.B2Machine
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.EDFAccounting ANTLocal.Ch20.Berlekamp.Probability
open scoped ENNReal Classical
universe u

private theorem prior_matrix {F : Type*} [Field F] [Fintype F] (P : Program) (I : FieldRAM.Input F)
    (entry : ℕ) (s : State F) (init : countedRandomRun P I entry=PMF.pure (s,0))
    (live : s.status=.running) (lower : ℕ) (matrix : lower≤s.fieldSpace) (fuel : ℕ)
    (z : State F) (support : z ∈ (RandomFieldRAM.run P I fuel).support) (done : z.status=.done) :
    lower ≤ z.fieldSpace := by
  rw [←erase_counted_run P I fuel,PMF.mem_support_map_iff] at support
  obtain ⟨y,hit,rfl⟩ := support
  by_cases early : fuel<entry
  · rw [←countedPrefix_initial] at hit
    obtain ⟨t,arrived,rest⟩ := extend_prefix early.le hit
    rw [countedPrefix_initial,init,PMF.mem_support_pure_iff] at arrived
    subst t
    rw [prefix_absorb _ _ _ (countedDone_absorb P y done),PMF.mem_support_pure_iff] at rest
    have eq := congrArg (fun x : State F × ℕ => x.1.status) rest
    simp [live,done] at eq
  · rw [show fuel=entry+(fuel-entry) by omega,advance_after_entry P I entry (s,0) init] at hit
    have mono : Observable (countedRandomStep (F:=F) P) (fun v => (v.1.fieldSpace:ℝ≥0∞)) :=
      fun old new step => by change (old.1.fieldSpace:ℝ≥0∞) ≤ (new.1.fieldSpace:ℝ≥0∞); exact_mod_cast (counted_step_resources P old new step).1
    have bound : s.fieldSpace ≤ y.1.fieldSpace := by exact_mod_cast mono.prefix _ hit
    exact matrix.trans bound

abbrev RoundTransport (F : Type u) [Field F] [Fintype F] : Type (u+1) :=
  ∀ (R : State F × ℕ → Prop) (E O : State F × ℕ → ℝ≥0∞) (s : State F × ℕ),
    s.1.pc=headAt → EDFRound.{u} b2Tape R E O s → EDFRound.{u} combinedTape R E O s

theorem combined_bound_of_transport {F : Type u} [Field F] [Fintype F] (f : F[X])
    (mf : f.Monic) (sf : Squarefree f) (pos : 0<f.natDegree) (transport : RoundTransport F) :
    let D := f.natDegree
    let I := polynomialInput [Fintype.card F] [f]
    CountedRandomFieldRAM.LasVegasWithin combinedTape I (CompleteFactorization f)
      (8192*(D^3+D^2*Nat.size D*Nat.size (Fintype.card F))) (8192*(D+1)^2) ∧
    ∀ fuel s, s ∈ (RandomFieldRAM.run combinedTape I fuel).support → s.status=.done →
      I.fields.length+D^2 ≤ s.fieldSpace := by
  classical
  obtain ⟨r,g,entry,s,hb,actual,live,used,matrix⟩ := combined_start f mf sf pos
  let D := f.natDegree
  let q := Fintype.card F
  let I := polynomialInput [q] [f]
  let B := 8192*(D^3+D^2*Nat.size D*Nat.size q)
  let room := 8192*(D+1)^2
  have init : countedRandomRun combinedTape I entry=PMF.pure (s,0) := by
    rw [←countedPrefix_initial];exact actual.counted 0
  have inputSpan : I.fields.length=D+1 := by simp [I,D,polynomialInput,polynomialCoefficients]
  constructor
  swap
  · intro fuel z hit done
    change I.fields.length+D^2 ≤ _
    rw [inputSpan]
    exact prior_matrix combinedTape I entry s init live.live _ matrix fuel z hit done
  obtain ⟨p,product,good,unique,cop,cover⟩ := normalized_family f mf sf
  have monic (i : Fin (normalizedFactors f).card) := (good i).1
  have irred (i : Fin (normalizedFactors f).card) := (good i).2
  obtain ⟨e,coords⟩ := basis_coordinates p product irred cop hb
  let E := refinedEnergy p f g
  have step (u : State F × ℕ) (h : Ready f g u) (ongoing : u.1.status≠.done) :
      Nonempty (EDFRound combinedTape (Ready f g) E countedCost u) := by
    rcases u with ⟨a,n⟩
    rcases h with closed | ⟨done,parts,active,agenda⟩
    · exact False.elim (ongoing closed.1)
    · apply Nonempty.map (transport _ _ _ _ active.here)
      rcases eq_or_lt_of_le (r_from_agenda agenda mf sf hb) with eq|lt
      · exact refined_finish_round p (n:=n) active agenda mf sf pos hb eq
      · exact refined_factor_round p monic irred unique cover e coords (n:=n) active agenda mf sf pos hb lt
  obtain ⟨T,ready,done,progress,drift⟩ := makeRounds combinedTape (Ready f g) E countedCost step
  have initReady : T.Ready (s,0) := by
    rw [ready];exact .inr ⟨0,[f],live,BlockAgenda.initial mf pos⟩
  have safe (u : State F × ℕ) (h : T.Ready u) :
      u.1.fieldSpace ≤ I.fields.length+room ∧ (T.Done u → CompleteFactorization f (FieldRAM.readOutput u.1)) := by
    rw [ready] at h
    have le : maxSpace D ≤ I.fields.length+room := by
      have b : maxSpace D ≤ room := Nat.mul_le_mul_right _ (by decide)
      omega
    rcases h with ⟨_,space,output⟩|⟨_,_,active,_⟩
    · exact ⟨space.trans le,fun _ => output⟩
    · exact ⟨active.space.trans le,fun halted => nomatch active.live.symm.trans ((done u).mp halted)⟩
  have budget : countedCost (s,0)+E (s,0) ≤ (B:ℝ≥0∞) := by
    have cost : countedCost (s,0)=(s.fieldOps:ℝ≥0∞) := by simp [countedCost,totalFieldOperations]
    have energy := refinedEnergy_live p live 0
    change E (s,0)=6*(roundCharge D q:ℝ≥0∞)*
      dyadicPotential (2*Nat.size r+1) (unresolvedPairs p [f]).card at energy
    rw [cost,energy]
    have dsz : 1 ≤ Nat.size D := Nat.size_pos.mpr pos
    have qsz : 1 ≤ Nat.size q := Nat.size_pos.mpr Fintype.card_pos
    have lvl : 2*Nat.size r+1 ≤ 3*Nat.size D := by
      have le := Nat.size_le_size (r_le_degree mf sf hb)
      change Nat.size r ≤ Nat.size D at le
      omega
    have sumA : s.fieldOps+6*roundCharge D q*(2*Nat.size r+1) ≤ B := by
      dsimp only [roundCharge,B]; rw [max_eq_right qsz]
      change s.fieldOps ≤ 32*(D^3+D^2*Nat.size q) at used
      have step := Nat.mul_le_mul_left (6*(76*D^2*Nat.size q)) lvl
      have base := Nat.mul_le_mul_right (D^2*Nat.size q) dsz
      nlinarith only [used,step,base,Nat.zero_le (D^3),Nat.zero_le (D^2*Nat.size D*Nat.size q)]
    refine (add_le_add_right (mul_le_mul_left' (dyadicPotential_le_levels _ _) _) _).trans ?_
    exact_mod_cast sumA
  have extra (u : State F × ℕ) (_h : T.Ready u) : countedCost u ≤ countedCost u+(0:ℕ) := by simp
  simpa only [B,room,I,q,D,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
    counted_lasVegas_of_rounds combinedTape I T done entry (s,0) initReady init
      (CompleteFactorization f) (B:ℝ≥0∞) (ENNReal.natCast_ne_top _) room safe E drift budget
      countedCost progress 0 extra

end ANTLocal.Ch20.Berlekamp.Handoff
end
