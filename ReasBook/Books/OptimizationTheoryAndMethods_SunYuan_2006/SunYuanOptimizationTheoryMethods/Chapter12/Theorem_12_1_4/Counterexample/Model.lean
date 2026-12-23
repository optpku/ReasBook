/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4.Counterexample.Derivatives
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_2.Bridge
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_6_1

/-! # A smooth problem with one equality in two variables -/

noncomputable section

namespace LagrangeNewtonExample

open scoped Gradient

abbrev X := EuclideanSpace ℝ (Fin 2)
abbrev V := EuclideanSpace ℝ (Fin 1)

def point (u : ℝ) : X := !₂[-4*u^2,u]
def step (u : ℝ) : X := !₂[3,-1/(2*u)]
def multiplier : V := !₂[1]

@[simp] theorem point₀ (u : ℝ) : point u 0 = -4*u^2 := rfl
@[simp] theorem point₁ (u : ℝ) : point u 1 = u := rfl
@[simp] theorem step₀ (u : ℝ) : step u 0 = 3 := rfl
@[simp] theorem step₁ (u : ℝ) : step u 1 = -1/(2*u) := rfl
@[simp] theorem multiplier₀ : multiplier 0 = 1 := rfl

def cost (x : X) := ell (x 0) (x 1)
def con (x : X) := c (x 0) (x 1)

def problem : EqualityConstrainedProblem 2 1 where
  objective x := cost x + con x
  constraint _ x := con x

theorem smooth_cost : ContDiff ℝ 3 cost := by
  unfold cost ell b d r
  fun_prop

theorem smooth_con : ContDiff ℝ 3 con := by
  unfold con c r
  fun_prop

theorem smooth : ContDiff ℝ 3 problem.objective := smooth_cost.add smooth_con

theorem smooth_vector : ContDiff ℝ 3 problem.constraintVector := by
  exact (contDiff_piLp 2).2 fun _ => smooth_con

def line (x p : X) (t : ℝ) : X := x + t • p

@[simp] theorem line_zero (x p : X) : line x p 0 = x := by simp [line]

theorem line_d (x p : X) : HasDerivAt (line x p) p 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const p).const_add x)

theorem component {t : ℝ} {y : ℝ → X} {v : X} (hy : HasDerivAt y v t) (i : Fin 2) :
    HasDerivAt (fun s => y s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hy

theorem dot (x y : X) : inner ℝ x y = x 0*y 0 + x 1*y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem grad_line {f : X → ℝ} {x : X} (hf : DifferentiableAt ℝ f x)
    (v : X) (h : ∀ p : X, HasDerivAt (fun t => f (line x p t)) (inner ℝ v p) 0) :
    gradient f x = v := by
  apply ext_inner_right ℝ
  intro p
  have ha := hf.hasGradientAt.hasFDerivAt
  have hb : HasFDerivAt f (InnerProductSpace.toDual ℝ X (gradient f x))
      (line x p 0) := by rw [line_zero]; exact ha
  exact (hb.comp_hasDerivAt 0 (line_d x p)).unique (h p)

theorem grad_cost (x : X) :
    ∇ cost x = !₂[normal (x 0) (x 1), lateral (x 0) (x 1)] := by
  apply grad_line (smooth_cost.differentiable (by norm_num) x)
  intro p
  rw [dot]
  simpa only [line_zero] using!
    dell (component (line_d x p) 0) (component (line_d x p) 1)

theorem grad_con (x : X) :
    ∇ con x = !₂[1 - x 1 ^ 2, tangentC (x 0) (x 1)] := by
  apply grad_line (smooth_con.differentiable (by norm_num) x)
  intro p
  rw [dot]
  simpa only [line_zero] using!
    dc (component (line_d x p) 0) (component (line_d x p) 1)

theorem grad_obj (x : X) :
    ∇ problem.objective x = ∇ cost x + ∇ con x := by
  apply grad_line (smooth.differentiable (by norm_num) x)
  intro p
  rw [inner_add_left, grad_cost, grad_con, dot, dot]
  have ha := line_d x p
  simpa only [line_zero] using! (dell (component ha 0) (component ha 1)).fun_add
    (dc (component ha 0) (component ha 1))

theorem hess_component {f : X → ℝ} (h : ContDiff ℝ 3 f) (x p : X) (i : Fin 2) :
    HasDerivAt (fun t => gradient f (line x p t) i) (hessianAt f x p i) 0 := by
  have hg : ContDiffAt ℝ 2 (gradient f) x := by
    change ContDiffAt ℝ 2 (((InnerProductSpace.toDual ℝ X).symm) ∘ fderiv ℝ f) x
    exact (InnerProductSpace.toDual ℝ X).symm.contDiff.contDiffAt.comp
      x h.contDiffAt.fderiv_right_succ
  have ha : HasFDerivAt (gradient f) (hessianAt f x) (line x p 0) := by
    rw [line_zero]
    exact (hg.differentiableAt (by norm_num)).hasFDerivAt
  exact component (ha.comp_hasDerivAt 0 (line_d x p)) i

theorem hess_cost (u : ℝ) (p : X) :
    hessianAt cost (point u) p = !₂[hn u (p 0) (p 1), ht u (p 0) (p 1)] := by
  have ha := line_d (point u) p
  have hr : r (line (point u) p 0 0) (line (point u) p 0 1) = 0 := by
    simp [r]
  have h := hess_component smooth_cost (point u) p
  simp only [grad_cost] at h
  ext i
  fin_cases i
  · apply (h 0).unique
    simpa only [line_zero, point₁] using! dNormal (component ha 0) (component ha 1) hr
  · apply (h 1).unique
    simpa only [line_zero, point₁] using! dLateral (component ha 0) (component ha 1) hr

theorem lag_eq : (fun x => problem.lagrangian x multiplier) = cost := by
  funext x
  simp [EqualityConstrainedProblem.lagrangian, problem]

theorem hess_matrix (f : X → ℝ) (x p : X) :
    Matrix.toEuclideanLin (hessianMatrixAt f x) p = hessianAt f x p := by
  unfold hessianMatrixAt
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simp

end LagrangeNewtonExample
