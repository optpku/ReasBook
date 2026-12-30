/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SharpChoice

namespace FlatnessBits.SharpInverse
open Binary BitRoutine Columns VertexQuotient VertexDeterminant
open scoped Matrix
attribute [local irreducible] coordinate
variable {n : ℕ} {s : Bits}

def rationalize (f : CutMatrix.Code n) : Table n :=
  Matrix.of fun i j => GaugeCheck.cast (f i j)

theorem rationalized {f : CutMatrix.Code n} {V : ZMatrix n} (h : CutMatrix.Produces f s V) :
    Reads (rationalize f) s (V.map (Int.castRingHom ℚ)) :=
  fun i j => GaugeCheck.as_rat (h i j)

def inverse (f : CutMatrix.Code n) : CutMatrix.Code n := fun i j =>
  (coordinate (rationalize f) (fun k => literal ((1 : Shape n) k j)) i).seq RowArithmetic.num

theorem integral {f : BitRoutine} {z : ℤ} (h : f.Emits s (rational (z : ℚ))) :
    (f.seq RowArithmetic.num).Emits s (integer z) := by
  simpa only [Rat.num_intCast] using chain h (RowArithmetic.numerator _)

theorem paired {f : CutMatrix.Code n} {U V : ZMatrix n}
    (h : CutMatrix.Produces f s V) (hu : V * U = 1) :
    CutMatrix.Produces (inverse f) s U := by
  let F : ZMatrix n →+* Shape n := (Int.castRingHom ℚ).mapMatrix
  have he : F V * F U = 1 := by rw [← map_mul, hu, map_one]
  have hd : IsUnit (F V).det := by
    rw [isUnit_iff_ne_zero]
    have e := congrArg Matrix.det he
    rw [Matrix.det_mul, Matrix.det_one] at e
    intro hzero
    simp [hzero] at e
  have hi : Checked.shapeInverse (F V) = F U := by
    rw [Checked.inverse_q _ hd]
    exact Matrix.inv_eq_right_inv he
  intro i j
  apply integral
  have hr := solved (rationalize f) (F V) (rationalized h) _ (fun k => (1 : Shape n) k j)
    (fun k => constantQ ((1 : Shape n) k j) s) hd i
  rw [hi] at hr
  change (coordinate _ _ _).Emits s (rational ((F U * 1) i j)) at hr
  rw [mul_one] at hr
  exact hr

theorem computed {f : CutMatrix.Code n} {V : ZMatrix n}
    (h : CutMatrix.Produces f s V) (hv : IsUnit V.det) :
    CutMatrix.Produces (inverse f) s (Checked.integerInverse V) := by
  rw [Checked.inverse_z V hv]
  exact paired h (Matrix.mul_nonsing_inv V hv)

end FlatnessBits.SharpInverse
