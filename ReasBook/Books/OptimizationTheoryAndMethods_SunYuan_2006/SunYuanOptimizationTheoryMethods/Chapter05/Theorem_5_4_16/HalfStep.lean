/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_16
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23
import ReasLib.Optimization.BFGS.HessianUpdate.Coordinates

/-!
# Damped BFGS and restricted Broyden need not converge superlinearly

Take f(x) = ‖x‖² / 2, Hessian model I and step length 1/2 at every stage.
The Wolfe parameters 1/4, 3/4 work at every iterate. The iterates have
summable errors, but the distance quotient is identically 1/2. This example
applies both to the old 5.4.16 interface and to 5.4.23 without unit priority.
-/

noncomputable section

namespace SunYuan.HalfStep

open Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ

def f (x : V) := ‖x‖ ^ 2 / 2

theorem grad (x : V) : HasGradientAt f x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  unfold f
  simp_rw [div_eq_mul_inv]
  convert! (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.mul_const (2:ℝ)⁻¹ using 1
  ext z
  simp [InnerProductSpace.toDual_apply_apply]

theorem smooth : ContDiff ℝ 2 (f (n := n)) :=
  (contDiff_id.norm_sq (𝕜 := ℝ)).div_const 2

theorem minimizer : IsMinOn (f (n := n)) Set.univ 0 := by
  intro x _
  simp [f]
  positivity

theorem hess (x : V) :
    HasFDerivAt (gradient f) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (1 : M)) x := by
  rw [show gradient (f (n := n)) = id from funext fun x => (grad x).gradient]
  convert! hasFDerivAt_id (𝕜 := ℝ) x using 1
  ext z i
  simp [Matrix.toEuclideanCLM]

theorem lipschitz : HasLocalLipschitzHessianMatrixAt (f (n := n)) (fun _ => 1) 0 :=
  ⟨1,one_pos,fun x _ => hess x,0,le_rfl,fun x y _ _ => by simp⟩

theorem localMin : IsLocalMin (f (n := n)) 0 :=
  minimizer.isLocalMin (Filter.univ_mem)

def data : HasRestrictedBroydenLocalSuperlinearAssumptions Set.univ (f (n := n)) where
  convex_domain := convex_univ
  contDiffOn := smooth.contDiffOn
  xStar := 0
  xStar_mem := Set.mem_univ _
  isLocalMin := localMin
  hessian _ := 1
  hessian_hasFDerivAt x _ := hess x
  m := 1
  m_pos := one_pos
  uniform_convex _ _ u := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  ε := 1
  ε_pos := one_pos
  ball_subset_domain := Set.subset_univ _
  γ := 0
  hessian_lipschitz _ _ _ _ := by simp

theorem one (x : V) : Matrix.toEuclideanLin (1 : M) x = x := by
  simp [Matrix.toEuclideanLin]

theorem dot (x : V) : dotProduct x x = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

theorem inverse (s : V) : bfgsInverseUpdate 1 s s = 1 := by
  rw [bfgsInverseUpdate_eq_residualForm _ _ _ (by simp [Matrix.IsSymm])]
  simp

theorem direct (s : V) (θ : ℝ) : restrictedBroydenHessianUpdate 1 s s θ = 1 := by
  simp [restrictedBroydenHessianUpdate, restrictedBroydenHessianDirection]

variable (v : EuclideanSpace ℝ (Fin n))

def X (k : ℕ) : V := ((1/2:ℝ)^k) • v

theorem next (k : ℕ) : X v (k+1) = (1/2:ℝ) • X v k := by
  simp [X, smul_smul, pow_succ']

theorem update (k : ℕ) : X v (k+1) = X v k + (1/2:ℝ) • (-X v k) := by
  rw [next]
  module

theorem length (k : ℕ) : ‖X v k‖ = (1/2:ℝ)^k * ‖v‖ := by
  rw [X, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem sum : Summable (fun k => ‖X v k - 0‖) := by
  simp only [sub_zero, length]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _

theorem tends : Tendsto (X v) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using (sum v).tendsto_atTop_zero

variable {v} (hv : v ≠ 0)
include hv

theorem nonzero (k : ℕ) : X v k ≠ 0 :=
  smul_ne_zero (by positivity : (1/2:ℝ)^k ≠ 0) hv

theorem curvature (k : ℕ) :
    0 < dotProduct (X v (k+1) - X v k) (X v (k+1) - X v k) := by
  erw [dot (X v (k+1) - X v k)]
  apply pow_pos
  apply norm_pos_iff.mpr
  rw [update, add_sub_cancel_left]
  exact smul_ne_zero (by norm_num) (neg_ne_zero.mpr (nonzero hv k))

theorem not_qsuper : ¬ HasQSuperlinearConvergenceTo (X v) 0 := by
  intro h
  have he : qErrorRatio (X v) 0 1 = fun _ => 1/2 := by
    funext k
    have hn := norm_pos_iff.mpr (nonzero hv k)
    simp only [qErrorRatio_apply, sub_zero, next, norm_smul]
    norm_num
    field_simp
  have ht := h.ratio_tendsto
  rw [he] at ht
  have := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num at this

theorem not_super : ¬ HasSuperlinearConvergenceTo (X v) 0 := by
  intro h
  obtain ⟨k,hk⟩ := (h.isLittleO.bound (show (0:ℝ) < 1/4 by norm_num)).exists
  simp only [sub_zero, next, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _),
    abs_of_pos (by norm_num : (0:ℝ)<1/2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/2 * ‖X v k‖)] at hk
  linarith [norm_pos_iff.mpr (nonzero hv k)]

def run (v : V) : GeneralQuasiNewtonMethod (f (n := n)) where
  ε := 0
  x := X v
  H _ := Matrix.toEuclideanLin (1 : M)
  g := X v
  d k := -X v k
  α _ := 1/2
  epsilon_nonneg := le_rfl
  hasGradientAt _ := grad _
  direction_eq _ _ := by rw [one]
  stepSize_pos _ _ := by norm_num
  update k _ := update v k
  stationaryContinuation k hk := by
    rw [next, norm_le_zero_iff.mp hk, smul_zero]
  quasiNewtonEquation k _ := one _

theorem bfgs : IsBFGSMethod (run v) := by
  refine ⟨rfl,fun k _ => curvature hv k,fun k _ => ?_⟩
  simp [run, GeneralQuasiNewtonMethod.matrix, inverse]

def restricted (v : V) (hv : v ≠ 0) : RestrictedBroydenMethod Set.univ (f (n := n)) where
  B0 := 1
  x := X v
  B _ := 1
  g := X v
  d k := -X v k
  α _ := 1/2
  θ := 1/2
  iterates_mem _ := Set.mem_univ _
  B_zero := rfl
  hasGradientAt _ := grad _
  direction_eq _ := by simp
  stepSize_pos _ := by norm_num
  update := update v
  theta_mem := by norm_num
  secant_curvature_pos := curvature hv
  step_quadratic_pos k := by rw [one]; exact curvature hv k
  broyden_update k := (direct _ _).symm
  rho := 1/4
  sigma := 3/4
  wolfeParameters := ⟨by norm_num,by norm_num,by norm_num⟩
  armijo k := by
    rw [next, f, f, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have he : dotProduct (X v k) (-X v k) = -‖X v k‖^2 := by
      simp [dot]
    erw [he]
    nlinarith [sq_nonneg ‖X v k‖]
  curvature k := by
    rw [next]
    simp [dotProduct_neg, smul_dotProduct, dot]
    nlinarith [sq_nonneg ‖X v k‖]

theorem bfgs_counterexample :
    ∃ A : GeneralQuasiNewtonMethod (f (n := n)), IsBFGSMethod A ∧
      ContDiff ℝ 2 (f (n := n)) ∧ HasLocalLipschitzHessianMatrixAt f (fun _ : V => 1) 0 ∧
      IsLocalMin (f (n := n)) 0 ∧ Tendsto A atTop (𝓝 0) ∧
      Summable (fun k => ‖A k - 0‖) ∧ ¬ HasQSuperlinearConvergenceTo A 0 :=
  ⟨run v, bfgs hv, smooth, lipschitz, localMin, tends v, sum v, not_qsuper hv⟩

theorem restricted_counterexample :
    ∃ A : RestrictedBroydenMethod Set.univ (f (n := n)),
      A.B0.PosDef ∧ A.rho < 1/2 ∧ ¬ A.UnitFirst ∧
      HasEventuallyLinearConvergenceTo A (data (n := n)).xStar ∧
      ¬ HasSuperlinearConvergenceTo A (data (n := n)).xStar ∧
      ¬ ((fun k => ‖RestrictedBroydenMethod.residual A k‖) =o[atTop] fun k => ‖gradient f (A k)‖) := by
  let A := restricted v hv
  have hb : A.B0.PosDef := Matrix.PosDef.one
  have hr : A.rho < 1/2 := by norm_num [A,restricted]
  have hn : ¬ HasSuperlinearConvergenceTo A (data (n := n)).xStar := not_super hv
  refine ⟨A,hb,hr,fun hu => hn (restrictedBroyden_qSuperlinear_of_wolfePowell f data A hb hr hu),
    ⟨tends v,1/2,by norm_num,?_⟩,hn,fun hr' => hn ?_⟩
  · filter_upwards with k
    change ‖X v (k+1) - 0‖ ≤ 1/2 * ‖X v k - 0‖
    rw [next, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  · exact restrictedBroyden_qSuperlinear_of_tendsto_and_residual_isLittleO
      f Set.univ data A (tends v) hr'

end SunYuan.HalfStep
