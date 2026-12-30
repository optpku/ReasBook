/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Word

/-! Fixed-width doubling with no auxiliary input, pre-encoding or delimiter.
The instruction pointer retains the previous bit, initially zero. Reading
the empty stack and halting costs two more steps. -/

namespace FlatnessBits.Binary

def doubleCode : Program :=
  [.pop false 6 2 3, .pop false 6 4 5,
   .emit false 0, .emit false 1, .emit true 0, .emit true 1, .halt]

def doubleCost (w : ℕ) : ℕ := 2 * w + 2

def double (x : Bits) : Option (Bits × ℕ) := run doubleCode x (doubleCost x.length)

private def state (pending : Bool) (input written : Bits) : Config :=
  { pc := if pending then 1 else 0, left := input, written := written }

private theorem step (p b : Bool) (xs acc : Bits) (k : ℕ) :
    execute doubleCode (k + 2) (state p (b :: xs) acc) =
    (do
      let t ← execute doubleCode k (state b xs (p :: acc))
      return (t.1, t.2 + 2)) := by
  cases h : execute doubleCode k (state b xs (p :: acc)) with
  | none => cases p <;> cases b <;>
      simp [execute,doubleCode,state,advance] at h ⊢ <;> simp [h]
  | some t => cases p <;> cases b <;>
      simp [execute,doubleCode,state,advance] at h ⊢ <;> simp [h]

private def shifted : Bool → Bits → Bits
  | _, [] => []
  | p, b :: xs => p :: shifted b xs

private theorem loop (p : Bool) (xs acc : Bits) :
    execute doubleCode (doubleCost xs.length) (state p xs acc) =
      some (acc.reverse ++ shifted p xs, doubleCost xs.length) := by
  induction xs generalizing p acc with
  | nil => cases p <;> simp [doubleCost,shifted,state,execute,doubleCode,advance]
  | cons b xs ih =>
    rw [List.length_cons, show doubleCost (xs.length + 1) = doubleCost xs.length + 2 by
      unfold doubleCost; omega, step, ih]
    simp [shifted]

private theorem shifted_word (w : ℕ) (z : ℤ) (p : Bool) :
    shifted p (word w z) = word w (2 * z + if p then 1 else 0) := by
  induction w generalizing z p with
  | zero => rfl
  | succ w ih =>
    have hlow : low (2 * z + if p then 1 else 0) = p := by
      cases p <;> simp [low]
    have hdiv : (2 * z + if p then 1 else 0) / 2 = z := by
      cases p <;> simp; omega
    have hrec : 2 * (z / 2) + (if low z then (1 : ℤ) else 0) = z := by
      simp only [low,decide_eq_true_eq]
      split <;> omega
    rw [word,word,shifted,hlow,hdiv,ih,hrec]

theorem double_word (w : ℕ) (z : ℤ) :
    double (word w z) = some (word w (2 * z), doubleCost w) := by
  simpa [double,run,state,shifted_word] using loop false (word w z) []


/-- If fewer instructions are available, this code cannot produce any output. -/
theorem double_too_short (x : Bits) {fuel : ℕ} (hf : fuel < doubleCost x.length) :
    run doubleCode x fuel = none := by
  have h : run doubleCode x (doubleCost x.length) =
      some (shifted false x, doubleCost x.length) := by
    simpa [run,state] using loop false x []
  cases he : run doubleCode x fuel with
  | none => rfl
  | some r =>
    obtain rfl := run_unique he h
    unfold run at he
    exact False.elim ((not_le.mpr hf) (cost_bounds he).2.1)

end FlatnessBits.Binary
