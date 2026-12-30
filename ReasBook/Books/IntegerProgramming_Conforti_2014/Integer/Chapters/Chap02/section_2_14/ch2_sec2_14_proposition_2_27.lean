/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import Mathlib.Logic.Basic
public import Mathlib
public import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_5.ch2_sec2_5_definition_2_29.SAT

public section

/-
Proposition 2.27. The source proposition is exact canonical reuse of
`imp_iff_not_or`: for propositions `A` and `B`, the implication `A → B`
is satisfied if and only if the logic statement `¬ A ∨ B` is satisfied.
-/
#check imp_iff_not_or


theorem exercise_2_24_cnf (a b c : Prop) :
    ((a ∧ b ∧ ¬ c) ∨ (¬ (a ∧ b) ∧ c)) ↔
      (a ∨ c) ∧ (b ∨ c) ∧ (¬ a ∨ ¬ b ∨ ¬ c) := by
  tauto

/-- The three clause inequalities and the falsification of the conclusion. -/
theorem exercise_2_24_ilp (a b c : ℤ) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    (((a = 1 ∧ b = 1 ∧ ¬ c = 1) ∨ (¬ (a = 1 ∧ b = 1) ∧ c = 1)) ↔
      1 ≤ a + c ∧ 1 ≤ b + c ∧ a + b + c ≤ 2) ∧
    (¬ (a = 1 ∨ b = 1 ∨ c = 1) ↔ a + b + c ≤ 0) ∧
    ¬ (1 ≤ a + c ∧ 1 ≤ b + c ∧ a + b + c ≤ 2 ∧ a + b + c ≤ 0) := by
  rw [exercise_2_24_cnf]
  omega

theorem exercise_2_25 {n m k : ℕ} (A : Fin m → SAT.Clause n) (B : Fin k → SAT.Clause n) :
    (∀ τ : Fin n → Bool, (∀ i, (A i).satisfiedBy τ) → (∀ j, (B j).satisfiedBy τ)) ↔
    (∀ τ : Fin n → Bool, ¬ (∀ i, (A i).satisfiedBy τ) ∨ (∀ j, (B j).satisfiedBy τ)) :=
  forall_congr' fun _ => imp_iff_not_or

end
