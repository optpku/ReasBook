/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthEnergy
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthThreshold
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WidthFourth

/-! A rational word comparison of the sharp width. The argument B is
the affine image matrix. For the displacement representation use its
inverse. This comparison alone admits the zero vector. -/
namespace FlatnessBits.WidthComparison
open FractionExpr FractionEval FractionRows WidthEnergy Polynomial FlatnessGeometry
variable {n : ℕ}

def expr (B : Columns.Shape n) (d : Fin n → ℤ) :=
  Expr.sub (WidthThreshold.rhs n) (.mul (.lit 16) (square (normSq B d)))

def run (B : Columns.Shape n) (d : Fin n → ℤ) := test (expr B d)

theorem execution (B : Columns.Shape n) (d : Fin n → ℤ) :
    run B d = some (WidthFourth.small B d, steps (expr B d)) := by
  rw [run, test_spec]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp only [expr, val, WidthThreshold.exact_value, square_val, evaluates,
    decide_eq_true_eq, sub_nonneg, WidthFourth.small, WidthFourth.energy]

theorem image (B : Columns.Shape n) (a : Fin n → ℚ) (d : Fin n → ℤ) (hb : IsUnit B.det) :
    WidthFourth.small B d = true ↔
      directional_width (rational_ellipsoid B a) d ≤ ellipsoid_flatness_bound n := by
  have hi := Matrix.isUnit_nonsing_inv_det B hb
  have h := WidthFourth.exact_width B⁻¹ a d hi
  rwa [Checked.inverse_q _ hi, Matrix.nonsing_inv_nonsing_inv B hb, ← image_eq_E_inv hb] at h

theorem polynomial : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (B : Columns.Shape k)
    (d : Fin k → ℤ), steps (expr B d) ≤ p.eval (WidthEnergy.size B d) := by
  obtain ⟨q, hq⟩ := WidthThreshold.bound
  refine ⟨WordPolynomial.limit (q + 2 * envelope + 16), ?_⟩
  intro k B d
  rw [WordPolynomial.limit_eval]
  refine (FractionCost.bound _).trans (FractionCost.mono ?_)
  have hn : k ≤ WidthEnergy.size B d := (arity d).trans (Nat.le_add_left _ _)
  have h := (hq k).trans (evalMono q hn)
  have he := WidthEnergy.bound B d
  simp only [expr, square, weight, eval_add, eval_mul, eval_ofNat]
  have hc : EncodingSize.rational 16 = 7 := by decide
  omega

end FlatnessBits.WidthComparison
