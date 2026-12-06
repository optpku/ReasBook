/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.DetRounds
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SampleRound
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SplitTail

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.EDFAccounting
open scoped ENNReal BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sampled_split_round {f g : F[X]} {k n : ℕ} {s : State F} {done tail : List F[X]}
    (h : Checkpoint f k s done (g::tail)) (hchar : ringChar F=2) (large : k < g.natDegree)
    (kpos : 0 < k) (sf : Squarefree f)
    (each : ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree=k) :
    Nonempty (EDFRound factorTape (EDFReady f k) (energy f k) watch (s,n)) := by
  classical
  let d := g.natDegree
  have pos : 0 < d := by omega
  have active : g∈done++g::tail := by simp
  have gm := (h.agenda.positive g active).1
  have dvd := h.agenda.dvd active
  obtain ⟨ticks,sample,positive,draw,context⟩ := sample_round (n:=n) h large
  have tailResults (a : Fin d → F) := split_tail hchar kpos h.agenda (context a) (degree_sample d a pos)
  choose tailFuel out executed ready draws charge using tailResults
  let law := PMF.uniformOfFintype (Fin d → F)
  refine ⟨⟨Fin d → F,law,Set.toFinite _,ticks,sample,tailFuel,out,positive,draw,fun a _ => executed a,
    fun a _ => .inr ⟨done,splitTodo g (splitValue g k a) tail,ready a⟩,?_,?_⟩⟩
  · intro a _ nonfinal
    have live := (ready a).live
    have found : out a∈(runPrefix (countedRandomStep factorTape) (tailFuel a) (sample a)).support := by
      rw [runPrefix_eq_continuation,executed a]
      simp
    have mono := (countedCost_observable factorTape).prefix (tailFuel a) found
    have enough : countedCost (s,n)+1 ≤ countedCost (sample a) := by
      have arith : s.fieldOps+n+1 ≤ (sample a).1.fieldOps+(sample a).2 := by
        rw [(context a).charge,(context a).draws]
        omega
      simpa [countedCost,totalFieldOperations,Nat.cast_add] using
        (show ((s.fieldOps+n+1 : ℕ) : ℝ≥0∞) ≤ (((sample a).1.fieldOps+(sample a).2 : ℕ) : ℝ≥0∞)
          from by exact_mod_cast arith)
    have counted := enough.trans mono
    simp [watch,h.live,live,h.controls.done,(ready a).controls.done]
    simpa only [add_assoc,add_left_comm,add_comm] using add_le_add_right counted (done.length : ℝ≥0∞)
  · rw [energy,statePotential_live h]
    have calcEnergy (a : Fin d → F) :
        energy f k (out a)=4*energyRate k F*(potential (splitTodo g (splitValue g k a) tail) : ℝ≥0∞) :=
      by rw [energy,statePotential_live (ready a)]
    simp only [mean,tsum_fintype,calcEnergy]
    exact split_cost_potential_drift g tail k hchar gm (sf.squarefree_of_dvd dvd) large kpos
      (fun p hp pdvd => each p hp (pdvd.trans dvd)) (splitValue g k)
      (fun a => by change g ∣ splitValue g k a - splitValue g k a; simp)
      (countedCost (s,n)) (energyRate k F) (fun a => countedCost (out a)) charge

end ANTLocal.Ch20.EDFMachine
end

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop
open ANTLocal.Ch20.EDFAccounting
open scoped ENNReal

/-- The finite factorization tape is independent of the field and its degree.
Each live round either finalizes a degree-k block or charges its draws and
arithmetic against the expected decrease in squared unresolved degrees. -/
theorem factorTape_correct {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F=2) (f : F[X]) (k : ℕ)
    (hm : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (kpos : 0 < k)
    (each : ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree=k) :
    CountedRandomFieldRAM.LasVegasWithin factorTape (polynomialInput [k,fieldCard F] [f])
      (factorSpec f k) (256*k*f.natDegree^2*Nat.size (fieldCard F)) (256*(f.natDegree+1)^2) := by
  classical
  let bound : ℕ := 256*k*f.natDegree^2*Nat.size (fieldCard F)
  let room : ℕ := 256*(f.natDegree+1)^2
  let input := polynomialInput [k,fieldCard F] [f]
  have oneRound (z : State F × ℕ) (ready : EDFReady f k z) (ongoing : z.1.status≠.done) :
      Nonempty (EDFRound factorTape (EDFReady f k) (energy f k) watch z) := by
    rcases ready with finished | ⟨done,todo,checkpoint⟩
    · exact False.elim (ongoing finished.1)
    cases todo with
    | nil => exact finish_round checkpoint kpos pos sf
    | cons p todo =>
      have lower := checkpoint.agenda.current_degree_ge sf each
      rcases eq_or_lt_of_le lower with eq|lt
      · exact leaf_round checkpoint sf each kpos eq.symm
      · exact sampled_split_round checkpoint hchar lt kpos sf each
  obtain ⟨T,H,stopped,progress,drift⟩ := makeRounds factorTape (EDFReady f k) (energy f k) watch oneRound
  obtain ⟨entry,s,start,live,zero⟩ := initial_checkpoint f k hm pos hchar
  have ready : T.Ready (s,0) := by rw [H]; exact .inr ⟨[],[f],live⟩
  have checked (z : State F × ℕ) (ok : T.Ready z) :
      z.1.fieldSpace ≤ input.fields.length+room ∧
        (T.Done z → factorSpec f k (FieldRAM.readOutput z.1)) := by
    rw [H] at ok
    obtain ⟨fit,out⟩ := ready_correct ok
    refine ⟨fit.trans ?_,fun hz => out ((stopped z).mp hz)⟩
    have enough : layoutBudget f ≤ room := by
      unfold layoutBudget room
      exact Nat.mul_le_mul_right _ (by decide)
    omega
  have energyStart : countedCost (s,0)+energy f k (s,0) ≤ (bound : ℝ≥0∞) := by
    have equal : 4*(64*k*Nat.size (fieldCard F))*(f.natDegree^2)=bound := by
      unfold bound
      ring
    have actual : countedCost (s,0)=0 := by simp [countedCost,totalFieldOperations,zero]
    rw [actual,zero_add,energy,statePotential_live live]
    simp only [potential,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    apply le_of_eq
    simpa only [energyRate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:ℝ≥0∞)) equal
  have watchStart (z : State F × ℕ) (ok : T.Ready z) :
      watch z ≤ countedCost z + (f.natDegree:ℝ≥0∞) := by
    rw [H] at ok
    exact watch_bound f k ok
  simpa only [input,bound,room,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    counted_lasVegas_of_rounds factorTape input T stopped entry (s,0) ready start
      (factorSpec f k) (bound : ℝ≥0∞) (ENNReal.natCast_ne_top _) room checked (energy f k)
      drift energyStart watch progress f.natDegree watchStart

end ANTLocal.Ch20.EDFMachine
end
