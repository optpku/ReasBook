/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddSplit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.SampleOnAgenda
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddDetRounds
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
variable {F : Type*} [Field F] [Fintype F]

theorem odd_split_round {f g : F[X]} {k n : ℕ} {s : State F} {done tail : List F[X]}
    (h : Checkpoint f k s done (g::tail)) (hchar : 2<ringChar F) (large : k < g.natDegree)
    (kpos : 0 < k) (sf : Squarefree f)
    (each : ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree=k) :
    Nonempty (EDFRound oddTape (EDFReady f k) (oddEnergy f k) watch (s,n)) := by
  classical
  let d := g.natDegree
  have pos : 0 < d := by omega
  have active : g∈done++g::tail := by simp
  have gm := (h.agenda.positive g active).1
  have dvd := h.agenda.dvd active
  obtain ⟨ticks,sample,positive,draw,context⟩ := sample_on_agenda oddTape oddFinish oddTape_sites.dispatch oddTape_sites.prepare oddTape_sites.draw (n:=n) h large
  have tailResults (a : Fin d → F) := odd_tail hchar kpos h.agenda (context a) (degree_sample d a pos)
  choose tailFuel out executed ready draws charge using tailResults
  let law := PMF.uniformOfFintype (Fin d → F)
  refine ⟨⟨Fin d → F,law,Set.toFinite _,ticks,sample,tailFuel,out,positive,draw,fun a _ => executed a,
    fun a _ => .inr ⟨done,splitTodo g (oddValue g k a) tail,ready a⟩,?_,?_⟩⟩
  · intro a _ nonfinal
    have live := (ready a).live
    have found : out a∈(runPrefix (countedRandomStep oddTape) (tailFuel a) (sample a)).support := by
      rw [runPrefix_eq_continuation,executed a]
      simp
    have mono := (countedCost_observable oddTape).prefix (tailFuel a) found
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
  · rw [oddEnergy,statePotential_live h]
    have calcEnergy (a : Fin d → F) :
        oddEnergy f k (out a)=6*oddRate k F*(potential (splitTodo g (oddValue g k a) tail) : ℝ≥0∞) :=
      by rw [oddEnergy,statePotential_live (ready a)]
    simp only [mean,tsum_fintype,calcEnergy]
    exact odd_drift g tail k hchar gm (sf.squarefree_of_dvd dvd) large kpos
      (fun p hp pdvd => each p hp (pdvd.trans dvd)) (oddValue g k)
      (fun a => by change g ∣ oddValue g k a - oddValue g k a; simp)
      (countedCost (s,n)) (oddRate k F) (fun a => countedCost (out a)) charge


section
variable [DecidableEq F]
theorem oddTape_correct {F : Type*} [Field F] [Fintype F]
    (hchar : 2<ringChar F) (f : F[X]) (k : ℕ)
    (hm : f.Monic) (sf : Squarefree f) (pos : 0 < f.natDegree) (kpos : 0 < k)
    (each : ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree=k) :
    CountedRandomFieldRAM.LasVegasWithin oddTape (polynomialInput [k,fieldCard F] [f])
      (factorSpec f k) (846*k*f.natDegree^2*Nat.size (fieldCard F)) (256*(f.natDegree+1)^2) := by
  classical
  let bound : ℕ := 846*k*f.natDegree^2*Nat.size (fieldCard F)
  let room : ℕ := 256*(f.natDegree+1)^2
  let input := polynomialInput [k,fieldCard F] [f]
  have oneRound (z : State F × ℕ) (ready : EDFReady f k z) (ongoing : z.1.status≠.done) :
      Nonempty (EDFRound oddTape (EDFReady f k) (oddEnergy f k) watch z) := by
    rcases ready with finished | ⟨done,todo,checkpoint⟩
    · exact False.elim (ongoing finished.1)
    cases todo with
    | nil => exact odd_finish checkpoint kpos pos sf
    | cons p todo =>
      have lower := checkpoint.agenda.current_degree_ge sf each
      rcases eq_or_lt_of_le lower with eq|lt
      · exact odd_leaf checkpoint sf each kpos eq.symm
      · exact odd_split_round checkpoint hchar lt kpos sf each
  obtain ⟨T,H,stopped,progress,drift⟩ := makeRounds oddTape (EDFReady f k) (oddEnergy f k) watch oneRound
  obtain ⟨entry,s,start,live,zero⟩ := odd_initial f k hm pos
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
  have energyStart : countedCost (s,0)+oddEnergy f k (s,0) ≤ (bound : ℝ≥0∞) := by
    have equal : 6*(141*k*Nat.size (fieldCard F))*(f.natDegree^2)=bound := by
      unfold bound
      ring
    have actual : countedCost (s,0)=0 := by simp [countedCost,totalFieldOperations,zero]
    rw [actual,zero_add,oddEnergy,statePotential_live live]
    simp only [potential,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    apply le_of_eq
    simpa only [oddRate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n:ℝ≥0∞)) equal
  have watchStart (z : State F × ℕ) (ok : T.Ready z) :
      watch z ≤ countedCost z + (f.natDegree:ℝ≥0∞) := by
    rw [H] at ok
    exact watch_bound f k ok
  simpa only [input,bound,room,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    counted_lasVegas_of_rounds oddTape input T stopped entry (s,0) ready start
      (factorSpec f k) (bound : ℝ≥0∞) (ENNReal.natCast_ne_top _) room checked (oddEnergy f k)
      drift energyStart watch progress f.natDegree watchStart


end

end ANTLocal.Ch20.CantorZassenhaus
