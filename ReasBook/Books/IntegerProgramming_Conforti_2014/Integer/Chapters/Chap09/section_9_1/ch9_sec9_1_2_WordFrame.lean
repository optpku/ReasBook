/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Adder

/-! Framing a word on the two-stack machine. Each successful pop emits a
marker and the original bit. The empty pop emits the terminator and halts. -/
namespace FlatnessBits.WordFrame

def code : Program :=
  [.pop false 5 1 2, .emit true 3, .emit true 4,
   .emit false 0, .emit true 0, .emit false 6, .halt]

def budget (w : ℕ) := 3 * w + 3

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1, a.2 + 1)

private theorem loop (x acc : Bits) :
    execute code (budget x.length) ⟨0, x, [], acc⟩ =
      some (acc.reverse ++ Binary.frame x, budget x.length) := by
  induction x generalizing acc with
  | nil => rw [Binary.frame, ← List.reverse_cons]; rfl
  | cons b x ih =>
    have e : execute code (budget x.length + 3) ⟨0, b :: x, [], acc⟩ =
        tick (tick (tick (execute code (budget x.length) ⟨0, x, [], b :: true :: acc⟩))) := by
      cases b <;> rfl
    rw [List.length_cons, show budget (x.length + 1) = budget x.length + 3 by
      unfold budget; omega, e, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Binary.frame]
    rfl

theorem execution (x : Bits) :
    run code x (budget x.length) = some (Binary.frame x, budget x.length) :=
  loop x []

theorem too_short (x : Bits) {f : ℕ} (hf : f < budget x.length) :
    run code x f = none := by
  cases h : run code x f with
  | none => rfl
  | some v =>
    obtain rfl := run_unique h (execution x)
    exact False.elim ((not_le.mpr hf) (cost_bounds h).2.1)

end FlatnessBits.WordFrame
