/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.GeometryBridge
import Mathlib.Analysis.Convex.KreinMilman

/-! The extreme points suffice to verify containment of a compact rational
polyhedron in the outer ellipsoid. Its defining matrix may be singular. -/

open scoped Matrix
open FlatnessGeometry FlatnessSupport

namespace FlatnessBits.OuterGeometry

variable {m n : ℕ}

theorem convex_E (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) :
    Convex ℝ (E C a) := by
  let a' : Fin n → ℝ := fun i ↦ (a i : ℝ)
  let B := C.map (Rat.castHom ℝ)
  intro x hx y hy r t hr ht hrt
  have hv : r • x + t • y - a' = r • (x - a') + t • (y - a') := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hrt, one_smul]
  change euclideanNorm (B *ᵥ (r • x + t • y - a')) ≤ 1
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact convex_euclideanUnitBall (x := B *ᵥ (x - a')) (y := B *ᵥ (y - a')) hx hy hr ht hrt

theorem convex_polyhedron (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Convex ℝ (rational_matrix_polyhedron A b) := by
  let B := A.map (Rat.castHom ℝ)
  intro x hx y hy r t hr ht hrt i
  change (B *ᵥ (r • x + t • y)) i ≤ (b i : ℝ)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) hr)
    (mul_le_mul_of_nonneg_left (hy i) ht)).trans_eq (by rw [← add_mul, hrt, one_mul])

theorem subset (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)
    (hk : IsCompact (rational_matrix_polyhedron A b))
    (he : Set.extremePoints ℝ (rational_matrix_polyhedron A b) ⊆ E C a) :
    rational_matrix_polyhedron A b ⊆ E C a := by
  rw [← closure_convexHull_extremePoints hk (convex_polyhedron A b)]
  exact closure_minimal (convexHull_min he (convex_E C a)) (isClosed_euclideanEllipsoid _ _)

end FlatnessBits.OuterGeometry
