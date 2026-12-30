/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClockStep
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueDebit

/-! The countdown word is changed only by the decrement program.
The value function appears only in termination and correctness proofs.
The visit cost includes the creation and use of the solver clock. -/
namespace FlatnessBits.ClockQueue
open LiftPath BranchTape Polynomial FrontierWeight QueuePolynomial
variable {k : ℕ}

def loop (cs : List ℕ) (code : Program) (ticks : Bits) (rs : Queue k) :
    Option (TapeEnd.Answer k × ℕ) :=
  match rs with
  | [] => some (none, 0)
  | r :: rest =>
    match _hd : QueueDebit.debit ticks with
    | none => none
    | some (ys, d) => do
      let (y, t) ← ClockStep.visit cs code r
      match y with
      | .found z => return (some z, d + t)
      | .next ts =>
        let (a, u) ← loop cs code ys (ts ++ rest)
        return (a, d + t + u)
termination_by CounterBits.value ticks
decreasing_by exact QueueDebit.decreases _hd

theorem unfold_step (cs : List ℕ) (code : Program) {ticks ys : Bits} {d : ℕ}
    (hd : QueueDebit.debit ticks = some (ys, d)) (r : Residual k) (rest : Queue k) :
    loop cs code ticks (r :: rest) = (do
      let (y, t) ← ClockStep.visit cs code r
      match y with
      | .found z => return (some z, d + t)
      | .next ts =>
        let (a, u) ← loop cs code ys (ts ++ rest)
        return (a, d + t + u)) := by
  rw [loop]
  split
  · rename_i he
    rw [hd] at he
    contradiction
  · rename_i _ _ he
    rw [hd] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    rfl

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β}
    {b : Option β} (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem certified (k : ℕ) (s : Solver) (cs : List ℕ) (hf : ClockStep.Fits s cs) (w : ℕ) :
    ∃ p : Polynomial ℕ, (∀ i, 0 < i → i ≤ k → EllipsoidCorrect s i) →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
      (ticks : Bits) (rs : Queue k), ticks.length ≤ w → live rs →
      PendingBranch.Covers A b rs → total rs ≤ CounterBits.value ticks →
    ∃ a t, loop cs s.code ticks rs = some (a, t) ∧ TapeEnd.valid A b a ∧
      t + TapeEnd.output a ≤ (iter p (total rs)).eval (storage rs) := by
  obtain ⟨p, hp⟩ := ClockStep.certified k s cs hf
  obtain ⟨q, hq⟩ := QueueDebit.certified
  let f := C (q.eval w) + p
  refine ⟨f, ?_⟩
  intro he m A b ticks rs
  induction hj : CounterBits.value ticks generalizing ticks rs with
  | zero =>
    intro _ _ hc ht
    cases rs with
    | nil => exact ⟨none, 0, by rw [loop], PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
      omega
  | succ j ih =>
    intro hw hl hc hj'
    cases rs with
    | nil => exact ⟨none, 0, by rw [loop], PendingBranch.infeasible A b hc, Nat.zero_le _⟩
    | cons r rs =>
      obtain ⟨bs, d, hd, hv, hlen, hcost⟩ := hq ticks (by omega)
      have hr := hl r List.mem_cons_self
      have hs := he _ hr.2 r.path.dimension
      obtain ⟨xs, y, t, u, hx, ht, hu, hy, hb⟩ := hp r hr.1 hr.2 hs
      have hle : r.costSize ≤ storage (r :: rs) := by rw [cons]; omega
      have cost : d + u + BranchStep.payload y ≤ f.eval (storage (r :: rs)) := by
        unfold f
        rw [Nat.add_assoc, eval_add, eval_C]
        exact Nat.add_le_add (hcost.trans (evalMono q hw)) (hb.trans (evalMono p hle))
      rw [unfold_step cs s.code hd]
      cases y with
      | found z =>
        refine ⟨some z, d + u, feed hu rfl, hc.1 (Set.mem_iUnion₂.mpr
          ⟨r, List.mem_cons_self, hy⟩), ?_⟩
        have h : 0 < total (r :: rs) := (positive r.s.n).trans_le (Nat.le_add_right _ _)
        have e := pay f (y := 0) (x := storage (r :: rs))
          (t := d + u + EncodingSize.integerVector z) h
          (by rw [Nat.add_zero]; exact cost.trans (Nat.le_add_left _ _))
        rw [base, Nat.add_zero] at e
        exact e
      | next ts =>
        obtain ⟨hl', hm, hdrop⟩ := ResidualMachine.moves s hl hs hx ht
        obtain ⟨hc', _⟩ := BranchProgress.progress A b hm hc
        obtain ⟨a, v, hrun, ha, hv'⟩ := ih bs (ts ++ rs) (by omega)
          (hlen.le.trans hw) hl' hc' (by omega)
        refine ⟨a, d + u + v, ?_, ha, ?_⟩
        · refine feed hu ?_
          exact feed hrun rfl
        · have hstep : d + u + storage (ts ++ rs) ≤
              storage (r :: rs) + f.eval (storage (r :: rs)) := by
            change d + u + storage ts ≤ _ at cost
            have : storage rs ≤ storage (r :: rs) := by rw [cons]; omega
            rw [append]
            omega
          rw [Nat.add_assoc]
          exact (Nat.add_le_add_left hv' _).trans (pay f hdrop hstep)

end FlatnessBits.ClockQueue
