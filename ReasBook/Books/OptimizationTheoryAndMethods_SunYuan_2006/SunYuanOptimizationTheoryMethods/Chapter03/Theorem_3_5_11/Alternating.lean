/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.Wells

/-!
# A nonconvergent sequence with unit least-eigenvalue directions

Even exact negative-gradient steps and both Wolfe tests can leave a
unit displacement between successive points. The polynomial and all
the derivatives are evaluated on the same two lines.
-/

noncomputable section

namespace SunYuan.WolfeWells

open Filter Topology Module.End
local notation "V" => EuclideanSpace ℝ (Fin 2)

def a : ℕ → ℝ
  | 0 => 0
  | k+1 => 1 - a k

def b (k : ℕ) : ℝ := (1/2:ℝ)^k
def x (k : ℕ) : V := W (a k) (b k)
def s (k : ℕ) : V := W 0 (-(b k)/2)
def d (k : ℕ) : V := W (1-2*a k) 0
def μ (k : ℕ) : ℝ := -(b k ^ 2)/2

theorem alt (k : ℕ) : a k = 0 ∨ a k = 1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rw [a]; rcases ih with h|h <;> simp [h]

theorem root (k : ℕ) : a k * (a k - 1) = 0 := by
  rcases alt k with h|h <;> simp [h]

theorem b_pos (k : ℕ) : 0 < b k := by unfold b; positivity

theorem b_succ (k : ℕ) : b (k+1) = b k / 2 := by unfold b; rw [pow_succ]; ring

theorem value (k : ℕ) : f (x k) = b k ^ 2 / 4 := by
  simp [f, r, x, W, root]
  ring

theorem grad (k : ℕ) : gradient f (x k) = W 0 (b k / 2) := by
  rw [gradient_formula]
  ext i
  fin_cases i <;> simp [g₁, g₂, r, x, W, root]
  ring

theorem neg_grad (k : ℕ) : s k = -gradient f (x k) := by
  rw [grad]
  ext i
  fin_cases i <;> simp [W, s, neg_div]

theorem dir_norm (k : ℕ) : ‖d k‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  rcases alt k with h|h <;> norm_num [d, W, h]

theorem direction (k : ℕ) : hessianAt f (x k) (d k) = μ k • d k := by
  rw [x, hessian _ _ (root k)]
  ext i
  fin_cases i <;> simp [d, W, μ]

theorem least_diag {F : V → ℝ} {p : V} {μ₁ μ₂ : ℝ} (hle : μ₁ ≤ μ₂)
    (hdi : ∀ v, hessianAt F p v = W (μ₁ * v 0) (μ₂ * v 1)) :
    IsLeast {v : ℝ | HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt F p)) v}
      μ₁ := by
  have hE : Matrix.toEuclideanLin (hessianMatrixAt F p) =
      (hessianAt F p).toLinearMap := by
    ext v
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    simp
  rw [hE]
  constructor
  · apply hasEigenvalue_of_hasEigenvector (x := W 1 0)
    refine ⟨mem_eigenspace_iff.mpr ?_, ?_⟩
    · change hessianAt F p (W 1 0) = _
      rw [hdi]
      ext i
      fin_cases i <;> simp [W]
    · intro he
      simpa [W] using congrArg (fun w : V => w 0) he
  intro v hv
  obtain ⟨w, he, hne⟩ := HasEigenvalue.exists_hasEigenvector hv
  have h : hessianAt F p w = v • w := mem_eigenspace_iff.mp he
  rw [hdi] at h
  have h0 := congrArg (fun z : V => z 0) h
  have h1 := congrArg (fun z : V => z 1) h
  simp only [W, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  by_cases hz : w 0 = 0
  · have hw : w 1 ≠ 0 := fun hj => hne (by ext i; fin_cases i <;> simp [hz,hj])
    exact hle.trans_eq (mul_right_cancel₀ hw h1)
  · exact (mul_right_cancel₀ hz h0).le

theorem least (k : ℕ) :
    IsLeast {v : ℝ | HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt f (x k))) v}
      (μ k) := by
  exact least_diag (by unfold μ; linarith [sq_nonneg (b k)] : μ k ≤ 1/2)
    (hessian _ _ (root k))
theorem curve (k : ℕ) : hessianQuadraticAt f (x k) (d k) = μ k := by
  rw [hessianQuadraticAt, direction, real_inner_smul_right,
    real_inner_self_eq_norm_sq, dir_norm]
  ring

theorem pair_s (k : ℕ) : inner ℝ (s k) (gradient f (x k)) = -(b k ^ 2)/4 := by
  rw [grad]
  simp [s, W, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem pair_d (k : ℕ) : inner ℝ (d k) (gradient f (x k)) = 0 := by
  rw [grad]
  simp [d, W, PiLp.inner_apply, Fin.sum_univ_two]

theorem initial (k : ℕ) : negativeCurvatureInitialCurvature f (x k) (s k) (d k) = -(b k^2) := by
  rw [negativeCurvatureInitialCurvature, pair_s, curve, μ]
  ring

theorem step (k : ℕ) : x (k+1) = negativeCurvatureSearchPath (x k) (s k) (d k) 1 := by
  ext i
  fin_cases i <;> simp [x, s, d, W, negativeCurvatureSearchPath, a, b_succ] <;> ring

theorem finalSlope (k : ℕ) :
    negativeCurvaturePathSlope f (x k) (s k) (d k) 1 = -(b k^2)/4 := by
  rw [negativeCurvaturePathSlope, ← step, grad, b_succ]
  simp [s, d, W, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem run :
    IsNegativeCurvatureDirectionSequenceOn f Set.univ (x 0) x s d (fun _ => 1) (1/4) (1/2) := by
  refine ⟨⟨rfl, fun _ => Set.mem_univ _, by constructor <;> norm_num,
    by constructor <;> norm_num, fun _ => zero_lt_one, step, ?_, neg_grad, ?_,
    fun k => (dir_norm k).le, ?_, ?_⟩, dir_norm⟩
  · intro k
    have hp := sq_pos_of_pos (b_pos k)
    refine Or.inl ⟨?_, by rw [pair_s]; linarith, (pair_d k).le⟩
    change hessianQuadraticAt f (x k) (d k) < 0
    rw [curve, μ]
    linarith
  · refine ⟨1, zero_lt_one, fun k => ?_⟩
    rw [neg_grad, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq]
    simp
  · intro k
    rw [value, value, b_succ, initial]
    linarith [sq_nonneg (b k)]
  · intro k
    rw [pair_d, initial, finalSlope]
    linarith [sq_nonneg (b k)]

theorem backtrack :
    IsNegativeCurvatureLineSearchSequence f x s d (fun _ => 0) (x 0) (1/4) (1/2) := by
  refine ⟨by constructor <;> norm_num, by constructor <;> norm_num, rfl, fun k => ?_⟩
  refine ⟨by simpa using step k, ?_, fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  rw [value, value, b_succ, pair_s, curve, μ]
  norm_num
  linarith [sq_nonneg (b k)]

theorem no_limit (p : V) : ¬ Tendsto x atTop (𝓝 p) := by
  intro hp
  have h := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousAt.tendsto.comp hp
  change Tendsto a atTop (𝓝 (p 0)) at h
  have hh := ((h.comp (tendsto_add_atTop_nat 1)).sub h).abs
  have he : (fun k => |a (k+1) - a k|) = fun _ => (1:ℝ) := by
    ext k
    rw [a]
    rcases alt k with h|h <;> norm_num [h]
  simp only [Function.comp_def, he, sub_self, abs_zero] at hh
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)

end SunYuan.WolfeWells
