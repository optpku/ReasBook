/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InputEquality

/-! Two independently composable solvers for raw reversal and comparison
after a reversed frame. All stack operations and halts are counted. -/
namespace FlatnessBits.FrameReverse
open Polynomial Binary

def code : Program :=
  [.pop false 3 1 2, .push true false 0, .push true true 0,
   .pop true 6 4 5, .emit false 3, .emit true 3, .halt]

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let p ← r
  return (p.1, p.2 + 1)

private theorem output (x acc : Bits) :
    execute code (2 * x.length + 2) ⟨3, [], x, acc⟩ =
      some (acc.reverse ++ x, 2 * x.length + 2) := by
  induction x generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    let f := 2 * x.length + 2
    have e : execute code (f + 2) ⟨3, [], b :: x, acc⟩ =
        tick (tick (execute code f ⟨3, [], x, b :: acc⟩)) := by cases b <;> rfl
    rw [List.length_cons, show 2 * (x.length + 1) + 2 = f + 2 by unfold f; omega, e]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

private theorem move (x a : Bits) :
    execute code (4 * x.length + 2 * a.length + 3) ⟨0, x, a, []⟩ =
      some (x.reverse ++ a, 4 * x.length + 2 * a.length + 3) := by
  induction x generalizing a with
  | nil =>
    have e : execute code (2 * a.length + 2 + 1) ⟨0, [], a, []⟩ =
        tick (execute code (2 * a.length + 2) ⟨3, [], a, []⟩) := rfl
    simp only [List.length_nil, mul_zero, zero_add]
    rw [e, output]
    rfl
  | cons b x ih =>
    let f := 4 * x.length + 2 * (b :: a).length + 3
    have e : execute code (f + 2) ⟨0, b :: x, a, []⟩ =
        tick (tick (execute code f ⟨0, x, b :: a, []⟩)) := by cases b <;> rfl
    rw [show 4 * (b :: x).length + 2 * a.length + 3 = f + 2 by
      unfold f; simp only [List.length_cons]; omega, e]
    unfold f
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

theorem execution (x : Bits) :
    run code x (4 * x.length + 3) = some (x.reverse, 4 * x.length + 3) := by
  simpa only [run, List.length_nil, List.append_nil, mul_zero, add_zero] using move x []

noncomputable def solver : Solver := ⟨code, 4 * X + 3⟩

theorem produces (x : Bits) : solver.Produces x x.reverse := by
  refine ⟨4 * x.length + 3, ?_⟩
  simpa only [solver, eval_add, eval_mul, eval_X, eval_ofNat] using execution x

/-- Extract the comparison stage from the framed execution. -/
theorem compare_execution (x y : Bits) :
    ∃ t, run InputEquality.code (frame x.reverse ++ y) (5 * x.length + 5) =
      some ([decide (x = y)], t) ∧ t ≤ 5 * x.length + 5 := by
  obtain ⟨k, hk, _⟩ := InputEquality.linear x y
  rw [InputEquality.check, InputEquality.framed] at hk
  simp only [Option.bind_eq_bind, Option.bind_some] at hk
  cases h : run InputEquality.code (frame x.reverse ++ y) (5 * x.length + 5) with
  | none => simp [h] at hk
  | some p =>
    obtain ⟨r,t⟩ := p
    have ht := (cost_bounds h).2.1
    cases r with
    | nil => simp [h] at hk
    | cons b r =>
      cases r with
      | cons => simp [h] at hk
      | nil =>
        rw [h] at hk
        have hb := (Prod.mk.inj (Option.some.inj hk)).1
        exact ⟨t, by rw [hb], ht⟩

noncomputable def compareSolver : Solver := ⟨InputEquality.code, 5 * X + 5⟩

theorem compare_spec (x y : Bits) :
    compareSolver.Produces (frame x.reverse ++ y) [decide (x = y)] := by
  obtain ⟨t,ht,_⟩ := compare_execution x y
  have hl (z : Bits) : z.length ≤ (frame z).length := by
    induction z with
    | nil => simp
    | cons b z ih => rw [frame, List.length_cons, List.length_cons, List.length_cons]; omega
  have hb : x.length ≤ (frame x.reverse ++ y).length := by
    have := hl x.reverse
    rw [List.length_reverse] at this
    rw [List.length_append]
    omega
  refine ⟨t, ?_⟩
  simp only [compareSolver, eval_add, eval_mul, eval_X, eval_ofNat]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le
    (show 5 * x.length + 5 ≤ 5 * (frame x.reverse ++ y).length + 5 by omega)
  rw [hd]
  exact stable ht d

end FlatnessBits.FrameReverse
