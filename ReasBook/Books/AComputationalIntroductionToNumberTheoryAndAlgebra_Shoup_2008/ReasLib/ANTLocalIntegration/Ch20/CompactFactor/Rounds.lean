/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Trial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CompactFactor.Init
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CompactFactor
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput CantorZassenhaus
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
variable {F : Type*} [Field F] [Fintype F]

def multiplier (odd : Bool) : ℕ := if odd then 6 else 4
noncomputable def credit (odd : Bool) (f : F[X]) (k : ℕ) (z : State F × ℕ) : ℝ≥0∞ :=
  (multiplier odd : ℝ≥0∞)*(rate odd k (Fintype.card F) : ℝ≥0∞)*(weight f k z.1 : ℝ≥0∞)

theorem recorded_split (odd : Bool) (ok : validMode odd F) (f g : F[X]) (k n : ℕ) (s : State F)
    (done tail : List F[X]) (h : Active f k s done (g::tail)) (large : k < g.natDegree)
    (hk : 0 < k) (sf : Squarefree f) (each : ∀ p : F[X], Irreducible p → p∣f → p.natDegree=k) :
    Nonempty (EDFRound (tape odd) (Ready f k) (credit odd f k) progress (s,n)) := by
  classical
  let d := g.natDegree
  have positive : 0 < d := by omega
  have active : g∈done++g::tail := by simp
  have gm := (h.agenda.positive g active).1
  have dvd := h.agenda.dvd active
  obtain ⟨ticks,sample,ticksPos,draw,readyDraw⟩ := draw_round odd f g k n s done tail h large sf hk each
  have tails (a : Fin d → F) := trial odd ok f g k n s done tail (sample a) a (readyDraw a) hk
  choose ticks' out result ready draws charge using tails
  let law := PMF.uniformOfFintype (Fin d → F)
  refine ⟨⟨Fin d → F,law,Set.toFinite _,ticks,sample,ticks',out,ticksPos,draw,fun a _ => result a,
    fun a _ => .inr ⟨done,_,ready a⟩,?_,?_⟩⟩
  · intro a _ _
    have live := (ready a).live
    have found : out a∈(runPrefix (countedRandomStep (tape odd)) (ticks' a) (sample a)).support := by
      rw [runPrefix_eq_continuation,result a];simp
    have mono := (countedCost_observable (tape odd)).prefix (ticks' a) found
    have enough : countedCost (s,n)+1 ≤ countedCost (sample a) := by
      have arith : s.fieldOps+n+1 ≤ (sample a).1.fieldOps+(sample a).2 := by
        rw [(readyDraw a).field,(readyDraw a).draws];omega
      simpa [countedCost,totalFieldOperations,Nat.cast_add] using
        (show ((s.fieldOps+n+1 : ℕ) : ℝ≥0∞) ≤ (((sample a).1.fieldOps+(sample a).2 : ℕ) : ℝ≥0∞) from by exact_mod_cast arith)
    simp [progress,h.live,live,h.count,(ready a).count]
    simpa only [add_assoc,add_left_comm,add_comm] using add_le_add_right (enough.trans mono) (done.length : ℝ≥0∞)
  · rw [credit,active_weight h]
    have cost (a : Fin d → F) : credit odd f k (out a) =
        (multiplier odd : ℝ≥0∞)*(rate odd k (Fintype.card F) : ℝ≥0∞)*
          (potential (splitTodo g (value odd g k a) tail) : ℝ≥0∞) := by
      rw [credit,active_weight (ready a),newTodo_potential]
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

private theorem deterministic_round {odd : Bool} {f : F[X]} {k n : ℕ} {s z : State F} {ticks : ℕ}
    (pos : 0 < ticks) (path : DetPath (tape odd) s z ticks)
    (next : Ready f k (z,n))
    (increase : z.status≠.done → progress (s,n)+1 ≤ progress (z,n))
    (drift : countedCost (z,n)+credit odd f k (z,n) ≤ countedCost (s,n)+credit odd f k (s,n)) :
    Nonempty (EDFRound (tape odd) (Ready f k) (credit odd f k) progress (s,n)) := by
  refine ⟨⟨PUnit,PMF.pure PUnit.unit,Set.toFinite _,ticks,fun _ => (z,n),fun _ => 0,fun _ => (z,n),
    pos,by simpa only [PMF.pure_map] using path.counted n,fun _ _ => rfl,fun _ _ => next,
    fun _ _ => increase,?_⟩⟩
  rw [mean_pure];exact drift

theorem one_round (odd : Bool) (ok : validMode odd F) (f : F[X]) (k : ℕ) (sf : Squarefree f)
    (hd : 0 < f.natDegree) (hk : 0 < k) (each : ∀ p : F[X], Irreducible p → p∣f → p.natDegree=k)
    (u : State F × ℕ) (h : Ready f k u) (live : u.1.status≠.done) :
    Nonempty (EDFRound (tape odd) (Ready f k) (credit odd f k) progress u) := by
  rcases u with ⟨s,n⟩
  rcases h with closed|⟨done,todo,ctx⟩
  · exact False.elim (live closed.1)
  cases todo with
  | nil =>
    let t := {s with pc:=finishPC}
    have begin := select_done odd f k s done ctx
    have raw : Records s (B f) done := by simpa using ctx.pool
    have hold : Records t (B f) done := records_frame _ _ _ _ raw
      (fun g hg => (ctx.agenda.positive g (List.mem_append_left _ hg)).2) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    obtain ⟨ticks,z,stop,hz,prod,ops,room⟩ := halt_run (tape odd) t finishPC k (Fintype.card F) f done
      (sites odd).done rfl ctx.live (ctx.controls.transport (fun _ _ => rfl)) hold ctx.limit ctx.count ctx.agenda sf hd hk
    have free : countedCost (z,n)=countedCost (s,n) := by simp [countedCost,totalFieldOperations,ops,t]
    refine deterministic_round (by omega) (begin.trans stop) (.inl ⟨hz,room.trans (max_le ctx.space le_rfl),prod⟩)
      (fun no => (no hz).elim) ?_
    have no : ¬Pending f k z := by rintro ⟨_,_,v⟩;rw [v.live] at hz;contradiction
    classical
    simp [credit,weight,no,free]
  | cons g tail =>
    have ge := ctx.agenda.current_degree_ge sf each
    rcases eq_or_lt_of_le ge with equal|lt
    · have next := select_next odd f k s done tail g ctx sf hk each
      rw [if_pos equal.symm] at next
      obtain ⟨ticks,z,pos,path,newCtx,ops⟩ := next
      have free : countedCost (z,n)=countedCost (s,n) := by simp [countedCost,totalFieldOperations,ops]
      refine deterministic_round pos path (.inr ⟨done++[g],tail,newCtx⟩) (fun _ => ?_) ?_
      · have count : s.naturals leafCount=done.length := ctx.count
        have run : s.status=.running := ctx.live
        simp [progress,run,newCtx.live,count,newCtx.count,free,List.length_append,add_assoc]
      · rw [credit,credit,active_weight ctx,active_weight newCtx,free]
        gcongr
        exact_mod_cast (show potential tail ≤ potential (g::tail) by change potential tail ≤ g.natDegree^2+potential tail;exact Nat.le_add_left _ _)
    · exact recorded_split odd ok f g k n s done tail ctx lt hk sf each

end ANTLocal.Ch20.CompactFactor
end
