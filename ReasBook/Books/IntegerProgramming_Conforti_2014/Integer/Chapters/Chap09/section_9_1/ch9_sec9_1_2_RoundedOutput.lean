/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedWinner

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
open BallSpace BallGain BallBox Columns FlatnessSupport
open Polynomial AxisCost
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem output_uniform : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    (compute U v).length ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  refine ⟨5 * (p.comp peakPoly + peakPoly) + 2 * X + 2,?_⟩
  intro r d U v hi hc
  let z := chosen U v
  let L := rational_linear_system_encoding_size U v
  have hn : d.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans
    (DirectionCharge.dimension U v hc)
  have hu : IsUnit (mat z).det := regular U v hi hc
  have hs : rational_linear_system_encoding_size (mat z) (vec z) ≤ peakPoly.eval L :=
    (Nat.le_add_left _ _).trans (chosen_peak U v hc)
  have hm := (hp d (mat z) hu).trans (evalMono p ((Nat.le_add_right _ _).trans hs))
  have hv : EncodingSize.rationalVector (vec z) ≤ peakPoly.eval L := (Nat.le_add_left _ _).trans hs
  change (system (solve (mat z) d) (vec z)).length ≤ _
  rw [inverse _ (triangular z) hu]
  apply (size_bounds _ _).2.trans
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_comp,rational_linear_system_encoding_size]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.add_le_add hm hv))
    (Nat.mul_le_mul_left 2 hn)) le_rfl

end FlatnessBits.Rounded
