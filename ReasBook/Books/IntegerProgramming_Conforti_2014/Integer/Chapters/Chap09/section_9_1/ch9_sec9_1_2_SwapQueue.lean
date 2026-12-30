/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapResidual
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualQueue

/-! Instantiate the residual queue with stack exchange, signed loads and
the wire writer, charging the new visit at every recursive step. -/
namespace FlatnessBits.SwapQueue
open ResidualStorage (encode nonempty)
open QueueInput (parse)
open QueueOutput (store debit stored)
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial
variable {k : ℕ}

def loop (k : ℕ) (ticks xs : Bits) : Option (TapeEnd.Answer k × ℕ) :=
  if xs = [] then some (none,0)
  else
    match _hd : QueueDebit.debit ticks with
    | none => none
    | some (ys, d) => do
      let (r,tail,i) ← parse k xs
      let (y,t) ← SwapResidual.visit r
      match y with
      | .found z => return (some z,d+i+t)
      | .next ts =>
        let (zs,g) := WireWriter.store ts tail
        let (a,u) ← loop k ys zs
        return (a,d+i+t+g+u)
termination_by CounterBits.value ticks
decreasing_by exact QueueDebit.decreases _hd

theorem unfold_step {ticks ys : Bits} {d i : ℕ}
    (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (rs : Queue k)
    (hi : parse k (encode (r :: rs)) = some (r, encode rs, i)) :
    loop k ticks (encode (r :: rs)) = (do
      let (y,t) ← SwapResidual.visit r
      match y with
      | .found z => return (some z,d+i+t)
      | .next ts =>
        let (a,u) ← loop k ys (encode (ts ++ rs))
        return (a,d+i+t+debit ts rs+u)) := by
  have hn : encode (r :: rs) ≠ [] := nonempty r (encode rs)
  rw [loop,if_neg hn]
  split
  · rename_i he
    rw [hd] at he
    contradiction
  · rename_i _ _ he
    rw [hd] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    simp only [hi,Option.bind_eq_bind,Option.bind_some,WireWriter.store_eq,stored]

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β}
    {b : Option β} (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem certified (k : ℕ) (w : ℕ) :
    ∃ p : Polynomial ℕ,
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (ticks : Bits) (rs : Queue k), ticks.length ≤ w → live rs →
      PendingBranch.Covers A b rs → total rs ≤ CounterBits.value ticks →
    ∃ a t, loop k ticks (encode rs) = some (a, t) ∧ TapeEnd.valid A b a ∧
      t + TapeEnd.output a ≤ (iter p (total rs)).eval (storage rs) := by
  obtain ⟨p, hp⟩ := SwapResidual.certified k
  obtain ⟨q, hq⟩ := QueueDebit.certified
  let g := C (q.eval w) + QueueInput.budget k + p
  let f := g + (QueueOutput.budget k).comp (X + g)
  refine ⟨f, ?_⟩
  intro m A b ticks rs
  induction hj : CounterBits.value ticks generalizing ticks rs with
  | zero =>
    intro _ _ hc ht
    cases rs with
    | nil => exact ⟨none, 0, by rw [loop,if_pos (show encode ([] : Queue k) = [] from rfl)], PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
      omega
  | succ j ih =>
    intro hw hl hc hj'
    cases rs with
    | nil => exact ⟨none, 0, by rw [loop,if_pos (show encode ([] : Queue k) = [] from rfl)], PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      obtain ⟨bs, d, hd, hv, hlen, hcost⟩ := hq ticks (by omega)
      have hr := hl r List.mem_cons_self
      obtain ⟨y, u, hu, hy, hprog, hb⟩ := hp r hr.1 hr.2
      have hle : r.costSize ≤ storage (r :: rs) := by rw [cons]; omega
      obtain ⟨i,hi,hi'⟩ := QueueInput.head r rs
      have cost : d + i + u + BranchStep.payload y ≤ g.eval (storage (r :: rs)) := by
        unfold g
        rw [Nat.add_assoc (d+i),eval_add,eval_add,eval_C]
        exact Nat.add_le_add (Nat.add_le_add (hcost.trans (evalMono q hw)) hi')
          (hb.trans (evalMono p hle))
      rw [unfold_step hd r rs hi]
      cases y with
      | found z =>
        refine ⟨some z, d + i + u, feed hu rfl, hc.1 (Set.mem_iUnion₂.mpr
          ⟨r, List.mem_cons_self, hy⟩), ?_⟩
        have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
        have e := pay f (y := 0) (x := storage (r :: rs))
          (t := d + i + u + EncodingSize.integerVector z) h
          (by
              rw [Nat.add_zero]
              unfold f
              rw [eval_add]
              exact (cost.trans (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _))
        rw [base, Nat.add_zero] at e
        exact e
      | next ts =>
        obtain ⟨hl', hm, hdrop⟩ := hprog rs ts hl rfl
        obtain ⟨hc', _⟩ := BranchProgress.progress A b hm hc
        obtain ⟨a, v, hrun, ha, hv'⟩ := ih bs (ts ++ rs) (by omega)
          (hlen.le.trans hw) hl' hc' (by omega)
        let c := debit ts rs
        refine ⟨a,d+i+u+c+v,?_,ha,?_⟩
        · refine feed hu ?_
          exact feed hrun rfl
        · have hstep : d + i + u + storage (ts ++ rs) ≤
              storage (r :: rs) + g.eval (storage (r :: rs)) := by
            change d + i + u + storage ts ≤ _ at cost
            have : storage rs ≤ storage (r :: rs) := by rw [cons]; omega
            rw [append]
            omega
          have hlen := (Nat.le_add_left _ _).trans hstep
          have hc : c ≤ ((QueueOutput.budget k).comp (X + g)).eval (storage (r :: rs)) := by
            rw [eval_comp,eval_add,eval_X]
            exact (QueueOutput.charge ts rs).trans (evalMono _ hlen)
          rw [Nat.add_assoc (d+i+u+c)]
          refine (Nat.add_le_add_left hv' _).trans (pay f hdrop ?_)
          unfold f
          rw [eval_add]
          omega

end FlatnessBits.SwapQueue
