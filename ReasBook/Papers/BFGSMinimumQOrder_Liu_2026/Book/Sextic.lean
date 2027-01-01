/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Theorem_6

open Filter Topology Asymptotics QConvergence
noncomputable section
namespace BFGS

def sextic (w : Space 2) : ℝ :=
  let a := w 0
  let b := w 1
  (a ^ 2 + b ^ 2) / 2 + a ^ 4 * b + 3 * a ^ 2 * b ^ 3 + 2 * b ^ 5 - 6 * a * b ^ 5 + 64 * (a ^ 2 + b ^ 2) ^ 3

namespace Sextic

theorem smooth : ContDiff ℝ 2 sextic := by
  have e (i : Fin 2) : ContDiff ℝ 2 (fun w : Space 2 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold sextic
  dsimp only
  fun_prop

theorem diff : Differentiable ℝ sextic := smooth.differentiable (by norm_num)

def dx (a b : ℝ) := a + 4 * a ^ 3 * b + 6 * a * b ^ 3 - 6 * b ^ 5 + 384 * a * (a ^ 2 + b ^ 2) ^ 2
def dy (a b : ℝ) := b + a ^ 4 + 9 * a ^ 2 * b ^ 2 + 10 * b ^ 4 - 30 * a * b ^ 4 + 384 * b * (a ^ 2 + b ^ 2) ^ 2

theorem first (x v : Space 2) :
    inner ℝ (gradient sextic x) v = dx (x 0) (x 1) * v 0 + dy (x 0) (x 1) * v 1 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v |>.const_add x
  have h := (diff _).hasFDerivAt.comp_hasDerivAt 0 hline
  rw [inner_gradient_left]
  simp only [zero_smul, add_zero, Function.comp_def] at h
  have d (i : Fin 2) : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
  have a := d 0
  have b := d 1
  have r := (a.pow 2).add (b.pow 2)
  have q := (((((r.div_const 2).add ((a.pow 4).mul b)).add
    (((a.pow 2).const_mul 3).mul (b.pow 3))).add ((b.pow 5).const_mul 2)).sub
    ((a.const_mul 6).mul (b.pow 5))).add ((r.pow 3).const_mul 64)
  apply h.unique
  refine q.congr_deriv ?_
  simp only [dx, dy, Pi.pow_apply, Pi.add_apply, zero_mul, add_zero]
  norm_num
  ring

theorem stationary : gradient sextic 0 = 0 := by
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [first]; simp [dx, dy]

def form (a b u v : ℝ) :=
  (u ^ 2 + v ^ 2) + (12 * a ^ 2 + 6 * b ^ 2) * b * u ^ 2 + (8 * a ^ 2 + 36 * b ^ 2) * a * (u * v) +
    (18 * a ^ 2 + 40 * b ^ 2) * b * v ^ 2 - 60 * b ^ 4 * (u * v) - 120 * a * b ^ 3 * v ^ 2 +
    384 * (a ^ 2 + b ^ 2) ^ 2 * (u ^ 2 + v ^ 2) + 1536 * (a ^ 2 + b ^ 2) * (a * u + b * v) ^ 2

set_option maxHeartbeats 800000 in
theorem second (x v : Space 2) :
    inner ℝ (fderiv ℝ (gradient sextic) x v) v = form (x 0) (x 1) (v 0) (v 1) := by
  have g : ContDiff ℝ 1 (gradient sextic) :=
    (InnerProductSpace.toDual ℝ (Space 2)).symm.toContinuousLinearEquiv.contDiff.comp
      (smooth.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞)))
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v |>.const_add x
  have h := ((g.differentiable_one _).hasFDerivAt.comp_hasDerivAt 0 hline).inner ℝ
    (hasDerivAt_const (0 : ℝ) v)
  simp only [Function.comp_def, zero_smul, add_zero, inner_zero_right, zero_add, first] at h
  have d (i : Fin 2) : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
  have a := d 0
  have b := d 1
  have r := (a.pow 2).add (b.pow 2)
  have p := (((a.add (((a.pow 3).const_mul 4).mul b)).add
    ((a.const_mul 6).mul (b.pow 3))).sub ((b.pow 5).const_mul 6)).add
    ((a.const_mul 384).mul (r.pow 2))
  have q := ((((b.add (a.pow 4)).add (((a.pow 2).const_mul 9).mul (b.pow 2))).add
    ((b.pow 4).const_mul 10)).sub ((a.const_mul 30).mul (b.pow 4))).add
    ((b.const_mul 384).mul (r.pow 2))
  apply h.unique
  refine ((p.mul_const (v 0)).add (q.mul_const (v 1))).congr_deriv ?_
  simp only [form, Pi.pow_apply, Pi.add_apply, zero_mul, add_zero]
  norm_num
  ring

private theorem scalar (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ 1 / 2 - 60 * r ^ 3 + 234 * r ^ 4 := by
  by_cases h : r ≤ 3 / 10
  · have h1 : 0 ≤ 234 * r ^ 2 - 60 * r + 4 := by nlinarith [sq_nonneg (39 * r - 5)]
    nlinarith [mul_nonneg h1 (sq_nonneg r)]
  · nlinarith [mul_nonneg (show 0 ≤ 234 * r - 60 by linarith) (pow_nonneg hr 3)]

set_option maxHeartbeats 600000 in
theorem form_lower (a b u v : ℝ) : (1 / 2) * (u ^ 2 + v ^ 2) ≤ form a b u v := by
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha : |a| ≤ r := by nlinarith [sq_abs a, sq_nonneg b]
  have hb : |b| ≤ r := by nlinarith [sq_abs b, sq_nonneg a]
  have bound (p q c : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≤ q) (hc : |c| ≤ r) :
      |(p * a ^ 2 + q * b ^ 2) * c| ≤ q * r ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p * a ^ 2 + q * b ^ 2)]
    calc
      _ ≤ (q * a ^ 2 + q * b ^ 2) * r := by gcongr
      _ = q * r ^ 3 := by rw [← mul_add, ← hr2]; ring
  have h1 : |(12 * a ^ 2 + 6 * b ^ 2) * b| ≤ 12 * r ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 12 * a ^ 2 + 6 * b ^ 2)]
    calc
      _ ≤ ((12 : ℝ) * a ^ 2 + 12 * b ^ 2) * r := by gcongr; norm_num
      _ = 12 * r ^ 3 := by rw [← mul_add, ← hr2]; ring
  have h2 := bound 8 36 a (by norm_num) (by norm_num) (by norm_num) ha
  have h3 := bound 18 40 b (by norm_num) (by norm_num) (by norm_num) hb
  have h4 : |60 * b ^ 4| ≤ 60 * r ^ 4 := by rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 60)]; gcongr
  have h5 : |120 * a * b ^ 3| ≤ 120 * r ^ 4 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
    calc
      _ ≤ 120 * r * r ^ 3 := by gcongr
      _ = 120 * r ^ 4 := by ring
  have cross {p q : ℝ} (h : |p| ≤ q) : |p * (u * v)| ≤ q * ((u ^ 2 + v ^ 2) / 2) := by
    have ht : |u * v| ≤ (u ^ 2 + v ^ 2) / 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (u + v)], by nlinarith [sq_nonneg (u - v)]⟩
    rw [abs_mul]
    exact mul_le_mul h ht (abs_nonneg _) ((abs_nonneg _).trans h)
  have hv := mul_nonneg (scalar r hr) (show 0 ≤ u ^ 2 + v ^ 2 by positivity)
  have hp : 0 ≤ 1536 * (a ^ 2 + b ^ 2) * (a * u + b * v) ^ 2 := by positivity
  unfold form
  rw [show (a ^ 2 + b ^ 2) ^ 2 = r ^ 4 by rw [← hr2]; ring]
  linarith only [hv, hp, mul_le_mul_of_nonneg_right (abs_le.mp h1).1 (sq_nonneg u),
    (abs_le.mp (cross h2)).1, mul_le_mul_of_nonneg_right (abs_le.mp h3).1 (sq_nonneg v),
    (abs_le.mp (cross h4)).2, mul_le_mul_of_nonneg_right (abs_le.mp h5).2 (sq_nonneg v),
    mul_nonneg (pow_nonneg hr 3) (sq_nonneg u), mul_nonneg (pow_nonneg hr 3) (sq_nonneg v),
    mul_nonneg (pow_nonneg hr 4) (sq_nonneg u)]

theorem hessian_lower (x v : Space 2) :
    1 / 2 * ‖v‖ ^ 2 ≤ inner ℝ (fderiv ℝ (gradient sextic) x v) v := by
  rw [second, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact form_lower _ _ _ _

theorem objective : Objective sextic :=
  objective_of_lower smooth stationary (by norm_num : (0 : ℝ) < 1 / 2) hessian_lower

end Sextic
end BFGS
