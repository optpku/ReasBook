/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Complete
import Mathlib.Tactic

/-! Pay for a fast, variable-workspace EDF trial using the degree-square
potential of the actual compact agenda and the original split distribution. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor.Agenda
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput CantorZassenhaus CompactFactor
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
variable {F : Type*} [Field F] [Fintype F]

def After (extra : ℕ) (f : F[X]) (k : ℕ) (s : State F) := ∃ done todo, Active f k s done todo headPC extra

def StateReady (extra : ℕ) (f : F[X]) (k : ℕ) (v : State F × ℕ) : Prop :=
  (v.1.status=.done ∧ v.1.fieldSpace ≤ cap f+extra ∧ factorSpec f k (FieldRAM.readOutput v.1)) ∨ After extra f k v.1

noncomputable def squareWeight (extra : ℕ) (f : F[X]) (k : ℕ) (s : State F) : ℕ := by
  classical
  exact if h : After extra f k s then potential (Classical.choose (Classical.choose_spec h)) else 0

theorem activeWeight {extra : ℕ} {f : F[X]} {k : ℕ} {s : State F} {done todo : List F[X]} (h : Active f k s done todo headPC extra) :
    squareWeight extra f k s=potential todo := by
  classical
  have pending : After extra f k s := ⟨done,todo,h⟩
  rw [squareWeight,dif_pos pending]
  have other := Classical.choose_spec (Classical.choose_spec pending)
  rw [other.suffix_eq h]

/-- Exact output and cost that the fast trial returns to the compact dispatcher. -/
def TrialReturns (P : Program) (odd : Bool) (extra price : ℕ) (f : F[X]) (k : ℕ) : Prop :=
  ∀ [DecidableEq F] (g : F[X]) (n : ℕ) (s : State F) (done tail : List F[X])
    (u : State F × ℕ) (a : Fin g.natDegree → F), Sampled f g k n s done tail u a extra →
    0<k → k<g.natDegree →
    let v := value odd g k a
    let left := monicGCD v g
    let right := g/left
    ∃ t z, continueCountedKernel P t u=PMF.pure z ∧
      Active f k z.1 done (newTodo g left right tail) headPC extra ∧ z.2=n+g.natDegree ∧
      countedCost z ≤ countedCost (s,n)+(price : ℝ≥0∞)*(g.natDegree : ℝ≥0∞)^2

noncomputable def reserve (extra price : ℕ) (odd : Bool) (f : F[X]) (k : ℕ) (z : State F × ℕ) : ℝ≥0∞ :=
  (multiplier odd : ℝ≥0∞)*(price : ℝ≥0∞)*(squareWeight extra f k z.1 : ℝ≥0∞)

theorem sampled_round (P : Program) (sites : AgendaSites P) (extra price : ℕ) (odd : Bool) (ok : validMode odd F) (f g : F[X]) (k n : ℕ) (s : State F)
    (done tail : List F[X]) (child : TrialReturns P odd extra price f k) (h : Active f k s done (g::tail) headPC extra) (large : k < g.natDegree)
    (hk : 0 < k) (sf : Squarefree f) (each : ∀ p : F[X], Irreducible p → p∣f → p.natDegree=k) :
    Nonempty (EDFRound P (StateReady extra f k) (reserve extra price odd f k) progress (s,n)) := by
  classical
  let d := g.natDegree
  have positive : 0 < d := by omega
  have active : g∈done++g::tail := by simp
  have gm := (h.agenda.positive g active).1
  have dvd := h.agenda.dvd active
  obtain ⟨ticks,sample,ticksPos,draw,readyDraw⟩ := draw_round_at P sites extra f g k n s done tail h large sf hk each
  have tails (a : Fin d → F) := child g n s done tail (sample a) a (readyDraw a) hk large
  choose ticks' out result ready draws charge using tails
  let law := PMF.uniformOfFintype (Fin d → F)
  refine ⟨⟨Fin d → F,law,Set.toFinite _,ticks,sample,ticks',out,ticksPos,draw,fun a _ => result a,
    fun a _ => .inr ⟨done,_,ready a⟩,?_,?_⟩⟩
  · intro a _ _
    have live := (ready a).live
    have found : out a∈(runPrefix (countedRandomStep P) (ticks' a) (sample a)).support := by
      rw [runPrefix_eq_continuation,result a];simp
    have mono := (countedCost_observable P).prefix (ticks' a) found
    have enough : countedCost (s,n)+1 ≤ countedCost (sample a) := by
      have arith : s.fieldOps+n+1 ≤ (sample a).1.fieldOps+(sample a).2 := by
        rw [(readyDraw a).field,(readyDraw a).draws];omega
      simpa [countedCost,totalFieldOperations,Nat.cast_add] using
        (show ((s.fieldOps+n+1 : ℕ) : ℝ≥0∞) ≤ (((sample a).1.fieldOps+(sample a).2 : ℕ) : ℝ≥0∞) from by exact_mod_cast arith)
    simp [progress,h.live,live,h.count,(ready a).count]
    simpa only [add_assoc,add_left_comm,add_comm] using add_le_add_right (enough.trans mono) (done.length : ℝ≥0∞)
  · rw [reserve,activeWeight h]
    have cost (a : Fin d → F) : reserve extra price odd f k (out a) =
        (multiplier odd : ℝ≥0∞)*(price : ℝ≥0∞)*
          (potential (splitTodo g (value odd g k a) tail) : ℝ≥0∞) := by
      rw [reserve,activeWeight (ready a),newTodo_potential]
    simp only [mean,tsum_fintype,cost]
    cases odd with
    | false =>
      exact split_cost_potential_drift g tail k ok gm (sf.squarefree_of_dvd dvd) large hk
        (fun p hp pdvd => each p hp (pdvd.trans dvd)) (splitValue g k)
        (fun a => by change g∣splitValue g k a-splitValue g k a;simp)
        (countedCost (s,n)) _ (fun a => countedCost (out a)) charge
    | true =>
      exact odd_drift g tail k ok gm (sf.squarefree_of_dvd dvd) large hk
        (fun p hp pdvd => each p hp (pdvd.trans dvd)) (oddValue g k)
        (fun a => by change g∣oddValue g k a-oddValue g k a;simp)
        (countedCost (s,n)) _ (fun a => countedCost (out a)) charge

private theorem deterministic_round {P : Program} {extra price : ℕ} {odd : Bool} {f : F[X]} {k n : ℕ} {s z : State F} {ticks : ℕ}
    (pos : 0 < ticks) (path : DetPath P s z ticks)
    (next : StateReady extra f k (z,n))
    (increase : z.status≠.done → progress (s,n)+1 ≤ progress (z,n))
    (drift : countedCost (z,n)+reserve extra price odd f k (z,n) ≤ countedCost (s,n)+reserve extra price odd f k (s,n)) :
    Nonempty (EDFRound P (StateReady extra f k) (reserve extra price odd f k) progress (s,n)) := by
  refine ⟨⟨PUnit,PMF.pure PUnit.unit,Set.toFinite _,ticks,fun _ => (z,n),fun _ => 0,fun _ => (z,n),
    pos,by simpa only [PMF.pure_map] using path.counted n,fun _ _ => rfl,fun _ _ => next,
    fun _ _ => increase,?_⟩⟩
  rw [mean_pure];exact drift

theorem one_round_at (P : Program) (sites : AgendaSites P) (extra price : ℕ) (odd : Bool) (ok : validMode odd F) (f : F[X]) (k : ℕ) (sf : Squarefree f)
    (hd : 0 < f.natDegree) (hk : 0 < k) (each : ∀ p : F[X], Irreducible p → p∣f → p.natDegree=k)
    (child : TrialReturns P odd extra price f k) (u : State F × ℕ) (h : StateReady extra f k u) (live : u.1.status≠.done) :
    Nonempty (EDFRound P (StateReady extra f k) (reserve extra price odd f k) progress u) := by
  rcases u with ⟨s,n⟩
  rcases h with closed|⟨done,todo,ctx⟩
  · exact False.elim (live closed.1)
  cases todo with
  | nil =>
    let t := {s with pc:=finishPC}
    have begin := select_done_at P sites extra f k s done ctx
    have raw : Records s (B f) done := by simpa using ctx.pool
    have hold : Records t (B f) done := records_frame _ _ _ _ raw
      (fun g hg => (ctx.agenda.positive g (List.mem_append_left _ hg)).2) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    obtain ⟨ticks,z,stop,hz,prod,ops,room⟩ := halt_run P t finishPC k (Fintype.card F) f done
      sites.done rfl ctx.live (ctx.controls.transport (fun _ _ => rfl)) hold ctx.limit ctx.count ctx.agenda sf hd hk
    have free : countedCost (z,n)=countedCost (s,n) := by simp [countedCost,totalFieldOperations,ops,t]
    refine deterministic_round (by omega) (begin.trans stop) (.inl ⟨hz,room.trans (max_le ctx.space (Nat.le_add_right _ _)),prod⟩)
      (fun no => (no hz).elim) ?_
    have no : ¬After extra f k z := by rintro ⟨_,_,v⟩;rw [v.live] at hz;contradiction
    classical
    simp [reserve,squareWeight,no,free]
  | cons g tail =>
    have ge := ctx.agenda.current_degree_ge sf each
    rcases eq_or_lt_of_le ge with equal|lt
    · have next := select_next_at P sites extra f k s done tail g ctx sf hk each
      rw [if_pos equal.symm] at next
      obtain ⟨ticks,z,pos,path,newCtx,ops⟩ := next
      have free : countedCost (z,n)=countedCost (s,n) := by simp [countedCost,totalFieldOperations,ops]
      refine deterministic_round pos path (.inr ⟨done++[g],tail,newCtx⟩) (fun _ => ?_) ?_
      · have count : s.naturals leafCount=done.length := ctx.count
        have run : s.status=.running := ctx.live
        simp [progress,run,newCtx.live,count,newCtx.count,free,List.length_append,add_assoc]
      · rw [reserve,reserve,activeWeight ctx,activeWeight newCtx,free]
        gcongr
        exact_mod_cast (show potential tail ≤ potential (g::tail) by change potential tail ≤ g.natDegree^2+potential tail;exact Nat.le_add_left _ _)
    · exact sampled_round P sites extra price odd ok f g k n s done tail child ctx lt hk sf each

end ANTLocal.Ch20.FastFactor.Agenda
end
