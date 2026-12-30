/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.SupportOracle

/-! Oracle calls and point/ray postprocessing, uniformly in the instance. -/
namespace EllipsoidCut.Grid.Support
open EncodingSize FixedQuery Homogeneous Opaque
open Truncate (directions)
open scoped Matrix
variable {n m k : ℕ}

lemma run_le (p : Solver n) (u : Vec (n+1)) {U : ℕ} (h : p.cost (tail u) ≤ U) :
    (run p u).2 ≤ pointCost (rationalVector u) U+2 := by
  simp only [run,polarPost,pointCost]
  unfold Solver.cost at h
  dsimp only at h
  cases he : (p.ask (tail u)).1 <;> rw [he] at h <;> simp only [Reply.size] at h
  case empty => dsimp only [Reply.size]; omega
  case improve d =>
    have hr : rationalVector (Replay.rayRow d) = 2+rationalVector d := by
      rw [split_bits,show tail (Replay.rayRow d) = d by ext; simp [Replay.rayRow,tail]]
      simp only [Replay.rayRow,Fin.cons_zero,show rational 0 = 2 by decide]
    dsimp only [Reply.size]
    have h1 : rational 1 = 3 := by decide
    omega
  case point x =>
    have hy := (lift_bits x).trans_le (Nat.add_le_add_left (show rationalVector x ≤ U by omega) _)
    have hq := Nat.add_le_add_left hy (rationalVector u)
    have hd := (QueryBits.dot_cost_le u (lift x)).trans (QueryBits.bound_mono hq)
    have hw := (QueryBits.dot_size_le u (lift x)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hq) 3)
    have ht := (QueryBits.lt_cost_le 1 (QueryBits.dot u (lift x)).1).trans
      (QueryBits.bound_mono (Nat.add_le_add_left hw (rational 1)))
    dsimp only [Reply.size]
    split <;> dsimp only <;> omega

theorem callback_rate {ι : Type*} {len dim : ι → ℕ} (hd : ∀ i, dim i ≤ len i)
    (p : ∀ i, Solver (dim i)) (π : Polynomial ℕ)
    (speed : ∀ i q, (p i).cost q ≤ π.eval (len i+rationalVector q)) :
    ∃ σ : Polynomial ℕ, ∀ i u, ((callback (p i)).run u).2 ≤ σ.eval (len i+1+rationalVector u) := by
  let I := Σ i, Vec (dim i+1)
  let S := fun z : I => len z.1+1+rationalVector z.2
  have q : Rate S (fun z => rationalVector z.2) := Rate.small fun _ => Nat.le_add_left _ _
  have hs : Rate S S := Rate.small fun _ => le_rfl
  have b := Rate.const S 2
  have c := Rate.const S 3
  have t := Rate.const S (rational 1)
  have u := hs.eval π
  have y := t.add u
  have z := q.add y
  have cmp := ((((t.add ((b.mul z).add c)).bits).add b).add y).add t
  have pt := (((((q.add u).add b).add y).add z.bits)).add cmp
  obtain ⟨σ,hσ⟩ := pt.add b
  apply wrap_rate (fun i => Nat.succ_le_succ (hd i)) (Rate.const _ 0) (fun i => supportCode (p i)) σ
  intro i x
  have hle := (speed i (tail x)).trans (poly_mono π
    (Nat.add_le_add (Nat.le_succ _) (tail_bits _)))
  exact (run_le _ _ hle).trans (hσ ⟨i,x⟩)

/-- Decision tree variant of the book's optimizer with direction leaves.
The reader of its output only sees the callback. -/
inductive Tree (n : ℕ)
  | emit (r : Reply n)
  | test (a : Vec n) (b : ℚ) (yes no : Tree n)

def Tree.run (q : Vec n) : Tree n → Reply n × ℕ
  | .emit r => (r,1)
  | .test a b y z =>
    let d := QueryBits.dot q a
    let t := QueryBits.lt b d.1
    let w := if t.1 then y.run q else z.run q
    (w.1,d.2+t.2+1+w.2)

def Tree.eval (q : Vec n) : Tree n → Reply n
  | .emit r => r
  | .test a b y z => if b < q ⬝ᵥ a then y.eval q else z.eval q

lemma Tree.correct (q : Vec n) (t : Tree n) : (t.run q).1 = t.eval q := by
  induction t with
  | emit => rfl
  | test a b y z ih jh =>
    simp only [Tree.run,Tree.eval,QueryBits.lt_iff,QueryBits.dot_eq,dotProduct]
    split <;> assumption

def Tree.solver (t : Tree n) : Solver n := ⟨fun q => t.run q⟩

end EllipsoidCut.Grid.Support
