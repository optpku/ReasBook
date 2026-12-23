/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.EscapeSteps
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.Stationarity
import Mathlib.Tactic.FinCases

/-! # Exact minimization on each ray in a two-dimensional smooth valley -/

noncomputable section

open Filter Real

namespace VariableEliminationMethod.Escape

abbrev E := EuclideanSpace ℝ (Fin 2)

def v (x y : ℝ) : E := WithLp.toLp 2 ![x,y]

@[simp] lemma v_zero (x y : ℝ) : v x y 0 = x := rfl
@[simp] lemma v_one (x y : ℝ) : v x y 1 = y := rfl

lemma dot (p q : E) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

def F (p : E) : ℝ := a (p 0) + exp (3 * p 0) * (p 1) ^ 2

lemma F_pos (p : E) : 0 < F p :=
  add_pos_of_pos_of_nonneg (a_pos _) (mul_nonneg (exp_pos _).le (sq_nonneg _))

lemma smooth : ContDiff ℝ 2 F := by
  change ContDiff ℝ 2 (fun p : E => exp (-(EuclideanSpace.proj (𝕜 := ℝ) 0 p)) +
    exp (3 * EuclideanSpace.proj (𝕜 := ℝ) 0 p) * (EuclideanSpace.proj (𝕜 := ℝ) 1 p)^2)
  fun_prop

def signAt (k : ℕ) : ℝ := (-1) ^ k

lemma sign_sq (k : ℕ) : signAt k ^ 2 = 1 := by
  rw [signAt, ← pow_mul, mul_comm, pow_mul]
  norm_num

lemma sign_succ (k : ℕ) : signAt (k + 1) = -signAt k := by
  simp [signAt, pow_succ]

def p (k : ℕ) : E := v (X k) (signAt k * b (X k))

def d (k : ℕ) : E := v 1 (-signAt k * m (X (k+1)))

def g (k : ℕ) : E := v (-2 * m (X k)) (2 * signAt k)

lemma grad (k : ℕ) : gradient F (p k) = g k := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := p k)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := p k)
  have hd := h0.neg.exp.add ((h0.const_mul 3).exp.mul (h1.pow 2))
  refine hd.hasGradientAt.gradient.trans ?_
  symm
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext q
  simp only [InnerProductSpace.toDual_apply_apply, dot, g, v_zero, v_one,
    add_apply, smul_apply, neg_apply,
    smul_eq_mul]
  change -2 * m (X k) * q 0 + 2 * signAt k * q 1 =
    a (X k) * (-q 0) + (exp (3 * X k) * ((2 • (signAt k * b (X k)) ^ (2-1:ℕ)) * q 1) +
     (signAt k * b (X k)) ^ 2 * (exp (3 * X k) * (3 * q 0)))
  rw [mul_pow (signAt k) _ 2, sign_sq, m]
  norm_num
  linear_combination (-(3 * b (X k) * q 0 + 2 * signAt k * q 1)) * b_inv (X k)

lemma update (k : ℕ) : p (k+1) = p k + step (X k) • d k := by
  ext i
  fin_cases i
  · change X (k+1) = X k + step (X k) * 1
    rw [mul_one, X]
  · change signAt (k+1) * b (X (k+1)) =
      signAt k * b (X k) + step (X k) * (-signAt k * m (X (k+1)))
    rw [sign_succ, X]
    linear_combination signAt k * (step_spec k).2

private lemma scalar_min {x w : ℝ} (hx : 15 ≤ x) (hw : -(1 / 6) ≤ w) :
    b x * a x + b x ^ 2 ≤
      b x * a (x + w) + exp (3*w) * (b x + m x * w) ^ 2 := by
  have hp : 0 ≤ w ^ 2 * (m x ^ 2 * (1 + 3*w) + 6 * b x * m x) :=
    mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) (b_pos _).le) (m_pos hx).le))
  rw [show a (x + w) = a x * exp (-w) by rw [a, a, neg_add, exp_add]]
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (-w))
    (mul_nonneg (b_pos x).le (a_pos x).le)
  have h2 := mul_le_mul_of_nonneg_right (add_one_le_exp (3*w))
    (sq_nonneg (b x + m x * w))
  have he : a x - 3 * b x - 2 * m x = 0 := by rw [m]; ring
  linear_combination hp + h1 + h2 + (w * b x) * he

/-- Comparison with all steps, including steps beyond the crossing. -/
theorem exact_ray (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    F (p (k+1)) ≤ F (p k + t • d k) := by
  let w := t - step (X k)
  have hw : -(1 / 6) ≤ w := by unfold w; linarith [(step_spec k).1.2]
  have hr : p k + t • d k = p (k+1) + w • d k := by
    rw [update]; unfold w; rw [sub_smul]; abel
  rw [hr]
  let x := X (k+1)
  have h0 : (p (k+1) + w • d k) 0 = x + w := by
    change x + w * 1 = _
    rw [mul_one]
  have h1 : (p (k+1) + w • d k) 1 = -signAt k * (b x + m x * w) := by
    change signAt (k+1) * b x + w * (-signAt k * m x) = _
    rw [sign_succ]; ring
  have hex : b x * exp (3 * (x+w)) = exp (3*w) := by
    rw [mul_add, exp_add, ← mul_assoc, b_inv, one_mul]
  unfold F
  rw [h0, h1, mul_pow, neg_sq, sign_sq, one_mul]
  change a x + exp (3*x) * (signAt (k+1) * b x) ^ 2 ≤ _
  rw [mul_pow, sign_sq, one_mul]
  apply (mul_le_mul_iff_right₀ (b_pos x)).mp
  rw [mul_add, mul_add (b x), ← mul_assoc (b x) _ (b x ^ 2), b_inv, one_mul,
    ← mul_assoc (b x) _ ((b x + m x * w) ^ 2), hex]
  exact scalar_min (X_ge _) hw

end VariableEliminationMethod.Escape
