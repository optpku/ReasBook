/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_6

-- Declarations for this item will be appended below by the statement pipeline.

/-- Feasible nonnegative integer points for the integer program from Exercise 1.7. -/
def exercise_1_7_feasible (x1 x2 : Nat) : Prop :=
  x2 ≤ x1 ∧ 6 * x1 + 2 * x2 ≤ 21

/-- Objective function for the integer program from Exercise 1.7. -/
def exercise_1_7_objective (x1 x2 : Nat) : Nat :=
  2 * x1 + x2

/-- remote integer-programming sorry cleanup Integer/Chapters/Chap01/section_1_7/ch1_sec1_7_exercise_1_7.lean. Exercise 1.7 (1): every feasible nonnegative integer point has objective value at most `7`. -/
theorem exercise_1_7_objective_le_seven {x1 x2 : Nat}
    (hfeas : exercise_1_7_feasible x1 x2) :
    exercise_1_7_objective x1 x2 ≤ 7 := by
  -- Expose the two linear constraints packaged by feasibility.
  rcases hfeas with ⟨h₁, h₂⟩
  -- Normalize the objective and discharge the resulting Presburger goal.
  simp only [exercise_1_7_objective] at h₁ h₂ ⊢
  omega

/-- Exercise 1.7 (2): the point `(3, 1)` is feasible and attains objective value `7`. -/
theorem exercise_1_7_optimal_point :
    exercise_1_7_feasible 3 1 ∧ exercise_1_7_objective 3 1 = 7 := by
  -- Evaluate the constraints and objective at the proposed optimal point.
  norm_num [exercise_1_7_feasible, exercise_1_7_objective]

namespace Exercise1_7

/-- In each tableau v is the capacity slack. The second nonbasic variable
is successively x-y, 2-y and 4-x-y. Each cut has been projected to x,y. -/
theorem cuts (x y : ℤ) (h : y ≤ x) (k : 6*x+2*y ≤ 21) :
    y ≤ 2 ∧ x+y ≤ 4 ∧ 2*x+y ≤ 7 := by
  let v := 21-6*x-2*y
  have hv : 0 ≤ v := by unfold v; linarith
  have h1 : y ≤ 2 := by
    have fr := gomory_two_slacks (x := x) (d := 8) (k := 2) (q := 2) (r := 5)
      hv (show 0 ≤ x-y by omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold v; ring)
    unfold v at fr
    linarith
  have h2 : x+y ≤ 4 := by
    have fr := gomory_two_slacks (x := x) (d := 6) (k := 2) (q := 2) (r := 5)
      hv (show 0 ≤ 2-y by omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold v; ring)
    unfold v at fr
    linarith
  have h3 : 2*x+y ≤ 7 := by
    have fr := gomory_two_slacks (x := x) (d := 4) (k := 2) (q := 3) (r := 1)
      hv (show 0 ≤ 4-x-y by omega) (by decide) (by decide) (by decide) (by decide)
      (by unfold v; ring)
    unfold v at fr
    linarith
  exact ⟨h1, h2, h3⟩

def stage0 (x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ y ≤ x ∧ 6*x+2*y ≤ 21
def stage1 (x y : ℝ) := stage0 x y ∧ y ≤ 2
def stage2 (x y : ℝ) := stage1 x y ∧ x+y ≤ 4
def stage3 (x y : ℝ) := stage2 x y ∧ 2*x+y ≤ 7

def Opt (P : ℝ → ℝ → Prop) (a b v : ℝ) :=
  P a b ∧ 2*a + b = v ∧ ∀ x y, P x y → 2*x + y ≤ v

theorem lp0 : Opt stage0 (21/8) (21/8) (63/8) ∧ ¬ stage1 (21/8) (21/8) := by
  refine ⟨⟨by norm_num [stage0], by norm_num, ?_⟩, by norm_num [stage1]⟩
  rintro x y ⟨_, _, h, k⟩
  linarith

theorem lp1 : Opt stage1 (17/6) 2 (23/3) ∧ ¬ stage2 (17/6) 2 := by
  refine ⟨⟨by norm_num [stage1, stage0], by norm_num, ?_⟩, by norm_num [stage2]⟩
  rintro x y ⟨⟨_, _, _, h⟩, k⟩
  linarith

theorem lp2 : Opt stage2 (13/4) (3/4) (29/4) ∧ ¬ stage3 (13/4) (3/4) := by
  refine ⟨⟨by norm_num [stage2, stage1, stage0], by norm_num, ?_⟩, by norm_num [stage3]⟩
  rintro x y ⟨⟨⟨_, _, _, h⟩, _⟩, k⟩
  linarith

theorem lp3 : Opt stage3 3 1 7 :=
  ⟨by norm_num [stage3, stage2, stage1, stage0], by norm_num, fun _ _ h => h.2⟩

theorem fractional_cut_optimum : exercise_1_7_feasible 3 1 ∧ exercise_1_7_objective 3 1 = 7 ∧
    ∀ x y, exercise_1_7_feasible x y → exercise_1_7_objective x y ≤ 7 := by
  refine ⟨exercise_1_7_optimal_point.1, exercise_1_7_optimal_point.2, ?_⟩
  rintro x y ⟨h, k⟩
  unfold exercise_1_7_objective
  exact_mod_cast (cuts x y (by exact_mod_cast h) (by exact_mod_cast k)).2.2

end Exercise1_7
