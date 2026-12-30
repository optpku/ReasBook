/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPoint
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordShapeInverse

/-! Word arithmetic for checking a proposed point. For image ellipsoids
we first compute the inverse and charge both stages. -/
namespace FlatnessBits.WordPointCost
open Polynomial
open Columns (Shape)

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (C : Shape n) (a : Fin n → ℚ)
    (z : Fin n → ℤ), ∃ t,
    WordMembership.ellipsoid (WordPoint.input z) C a = some (PointTest.check C a z,t) ∧
    t ≤ p.eval (PointTest.inputSize C a z) := by
  refine ⟨WordPolynomial.limit (11 + 2*(2*X) + (2*X)*(12 + 26*(2*X))), ?_⟩
  intro n C a z
  obtain ⟨t,ht,hb⟩ := WordPoint.ellipsoid_receipt C a z
  refine ⟨t,ht,?_⟩
  rw [WordPolynomial.limit_eval]
  simp only [eval_add,eval_mul,eval_ofNat,eval_X]
  exact hb

def image {n : ℕ} (C : Shape n) (a : Fin n → ℚ) (z : Fin n → ℤ) : Option (Bool × ℕ) := do
  let (B,t) ← WordShapeInverse.run C
  let (ok,u) ← WordMembership.ellipsoid (WordPoint.input z) B a
  return (ok,t+u)

theorem image_certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (C : Shape n) (a : Fin n → ℚ)
    (z : Fin n → ℤ), IsUnit C.det → ∃ ok t, image C a z = some (ok,t) ∧
    (ok = true ↔ Int.cast ∘ z ∈ rational_ellipsoid C a) ∧
    t ≤ p.eval (PointTest.inputSize C a z) := by
  obtain ⟨p,hp⟩ := WordShapeInverse.polynomial n
  obtain ⟨q,hq⟩ := certified
  refine ⟨p + q.comp (p + X), ?_⟩
  intro C a z hc
  obtain ⟨t,ht,hb⟩ := hq (Checked.shapeInverse C) a z
  refine ⟨PointTest.check (Checked.shapeInverse C) a z, WordShapeInverse.cost C + t, ?_, ?_, ?_⟩
  · simp [image,WordShapeInverse.execution C hc,ht]
  · rw [PointTest.check_iff, FlatnessGeometry.image_eq_E_inv hc, Checked.inverse_q C hc]
  · have h := (hp C hc).trans (evalMono p
      (show rational_matrix_encoding_size C ≤ PointTest.inputSize C a z by
        unfold PointTest.inputSize rational_linear_system_encoding_size
        omega))
    simp only [eval_add,eval_comp,eval_X]
    refine Nat.add_le_add (by omega) (hb.trans (evalMono q ?_))
    unfold PointTest.inputSize rational_linear_system_encoding_size at *
    omega

end FlatnessBits.WordPointCost
