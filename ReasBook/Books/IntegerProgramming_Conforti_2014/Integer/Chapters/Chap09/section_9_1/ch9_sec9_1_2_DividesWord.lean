/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordGcd

/-! Divisibility in an equality layer. Only the zero divisor bypasses
division. The count includes the magnitude conversion, both zero tests,
and any division. Preparing the initial words and host control are external. -/
namespace FlatnessBits.DividesWord
open Binary Polynomial

def test (divisor signed : Bits) : Option (Bool × ℕ) := do
  let (_, x, t) ← WordMagnitude.run signed
  let (zero, u) ← WordZero.test divisor
  if zero then
    let (ok, v) ← WordZero.test x
    return (ok, t+u+v)
  let (_, r, v) ← WordDivision.run x divisor
  let (ok, s) ← WordZero.test r
  return (ok, t+u+v+s)

def run (g : ℕ) (j : ℤ) : Option (Bool × ℕ) :=
  let w := g.size + 1 + (j.natAbs.size + 1)
  test (word w g) (word w j)

def cost (w g : ℕ) : ℕ :=
  WordMagnitude.cost w + (w+3) + (if g = 0 then 0 else WordDivision.cost w) + (w+3)

theorem execution (w g : ℕ) (j : ℤ) (hg : g.size + 1 ≤ w) (hj : EncodingSize.integer j ≤ w) :
    test (word w g) (word w j) = some (decide ((g : ℤ) ∣ j), cost w g) := by
  rw [test, WordMagnitude.execution w j hj, WordZero.execution w g hg]
  rw [EncodingSize.integer_eq] at hj
  have hd : decide ((g : ℤ) ∣ j) = decide (g ∣ j.natAbs) := by
    exact decide_eq_decide.mpr Int.natCast_dvd
  rw [hd]
  by_cases h : g = 0
  · subst g
    simp only [Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq, if_true,
      WordZero.execution w j.natAbs hj, cost, Nat.add_zero, zero_dvd_iff]
    rfl
  · have hr : (j.natAbs % g).size + 1 ≤ w :=
      (Nat.add_le_add_right (Nat.size_le_size (Nat.mod_le _ _)) _).trans hj
    have hm : decide (g ∣ j.natAbs) = decide (j.natAbs % g = 0) :=
      decide_eq_decide.mpr Nat.dvd_iff_mod_eq_zero
    simp only [Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq, if_neg h,
      WordDivision.execution w j.natAbs g hj hg h, WordZero.execution w _ hr, hm, cost]
    rfl

noncomputable def bound : Polynomial ℕ :=
  (2*X+2 + (X+3)) + (X+3) + WordGcd.division + (X+3)

theorem cost_le (w g : ℕ) : cost w g ≤ bound.eval w := by
  simp only [cost, bound, eval_add, eval_mul, eval_X, eval_ofNat, WordGcd.division_eval,
    WordMagnitude.cost, WordMagnitude.negCost]
  split <;> omega

theorem certified : ∃ p : Polynomial ℕ, ∀ (g : ℕ) (j : ℤ), ∃ t,
    run g j = some (decide ((g : ℤ) ∣ j), t) ∧
    t ≤ p.eval (g.size + 1 + EncodingSize.integer j) := by
  refine ⟨bound, fun g j ↦ ⟨_, ?_, cost_le _ g⟩⟩
  rw [run, EncodingSize.integer_eq]
  exact execution _ _ _ (Nat.le_add_right _ _) (by rw [EncodingSize.integer_eq]; omega)

end FlatnessBits.DividesWord
