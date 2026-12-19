/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_4
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import ReasLib.Optimization.QuasiNewton.ExactLineSearch
import ReasLib.Optimization.QuasiNewton.ScaledSecant

noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

section Chapter05Theorem547

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- Precisely clauses (a) and (b) of Assumption 5.4.2. The line-search theorems
need continuity of the Hessian, with no Lipschitz constant in their hypotheses. -/
structure QuasiNewtonMinimizer (D : Set Point) (f : Point → ℝ) where
  open_domain : IsOpen D
  convex_domain : Convex ℝ D
  contDiffOn : ContDiffOn ℝ 2 f D
  xStar : Point
  strong_local_min : IsStrongLocalMinOn f D xStar
  xStar_hessian_posDef : (quasiNewtonHessianMatrix f xStar).PosDef

def HasQuasiNewtonStrongLocalMinimizerAssumptions.toMinimizer
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : QuasiNewtonMinimizer D f :=
  ⟨h.open_domain, h.convex_domain, h.contDiffOn, h.xStar, h.strong_local_min,
    h.xStar_hessian_posDef⟩

theorem QuasiNewtonMinimizer.differentiable
    {D : Set Point} {f : Point → ℝ} (h : QuasiNewtonMinimizer D f)
    {x : Point} (hx : x ∈ D) : DifferentiableAt ℝ f x :=
  (h.contDiffOn.contDiffAt (h.open_domain.mem_nhds hx)).differentiableAt (by norm_num)

theorem QuasiNewtonMinimizer.gradient_eq_zero
    {D : Set Point} {f : Point → ℝ} (h : QuasiNewtonMinimizer D f) :
    gradient f h.xStar = 0 :=
  (isStationaryPoint_of_isLocalMin f _ (h.differentiable h.strong_local_min.mem)
    h.strong_local_min.isLocalMin).gradient_eq_zero

theorem QuasiNewtonMinimizer.strictGradient
    {D : Set Point} {f : Point → ℝ} (h : QuasiNewtonMinimizer D f) :
    HasStrictFDerivAt (gradient f) (fderiv ℝ (gradient f) h.xStar) h.xStar :=
  ((gradientContDiffOnDomain_of_contDiffOn h.open_domain h.contDiffOn).contDiffAt
    (h.open_domain.mem_nhds h.strong_local_min.mem)).hasStrictFDerivAt (by norm_num)

private theorem quasiNewton_matrix_pos
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (v : Point) (hv : v ≠ 0) :
    0 < inner ℝ v ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point) M v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hM.dotProduct_mulVec_pos (show v.ofLp ≠ 0 by simpa using hv)

theorem QuasiNewtonMinimizer.coercive
    {D : Set Point} {f : Point → ℝ} (h : QuasiNewtonMinimizer D f) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Point,
      c * ‖v‖ ^ 2 ≤ inner ℝ v (fderiv ℝ (gradient f) h.xStar v) := by
  apply QuasiNewton.exists_quadratic_lower_bound
  have hC2 := h.contDiffOn.contDiffAt (h.open_domain.mem_nhds h.strong_local_min.mem)
  rw [(gradientHasFDerivAt_quasiNewtonHessianMatrix hC2).fderiv]
  exact quasiNewton_matrix_pos h.xStar_hessian_posDef

/-- If the gradient vanishes at a generated point then the scaled update is
stationary from there on. Thus an infinite run avoiding its limit has nonzero gradients. -/
theorem ScaledQuasiNewtonSetup.ne_zero_of_ne_limit
    {D : Set Point} {F : Point → Point} {z : Point} (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (𝓝 z)) (k : ℕ) (hne : A.x k ≠ z) : F (A.x k) ≠ 0 := by
  intro hg
  have he : ∀ᶠ j in atTop, A.x j = A.x k := by
    filter_upwards [eventually_ge_atTop k] with j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j _ ih => rw [A.update, ih, hg, map_zero, smul_zero, sub_zero]
  exact hne (tendsto_nhds_unique tendsto_const_nhds (hx.congr' he))

/-- The positive definite search matrix gives a descent direction in (5.4.24). -/
theorem ScaledQuasiNewtonSetup.descent_of_posDef
    {D : Set Point} {f : Point → ℝ} (A : ScaledQuasiNewtonSetup (gradient f) D)
    (k : ℕ) (hB : (A.matrix k).PosDef) (hg : gradient f (A.x k) ≠ 0) :
    IsDescentDirectionAt f (A.x k) (-(A.BInv k (gradient f (A.x k)))) := by
  let d := A.BInv k (gradient f (A.x k))
  have hd : d ≠ 0 := by
    intro he
    exact hg (by rw [← A.rightInverse k (gradient f (A.x k)), show A.BInv k _ = 0 from he,
      map_zero])
  have hp := quasiNewton_matrix_pos hB d hd
  rw [A.matrix_toEuclideanCLM, show A.B k d = _ from A.rightInverse k (gradient f (A.x k)),
    real_inner_comm] at hp
  rw [isDescentDirectionAt_iff, inner_neg_right, neg_lt_zero]
  exact hp

/-- A positive exact line search gives the identity used in (5.4.28). -/
private theorem exactSearch_step_spec
    {D : Set Point} {f : Point → ℝ} (h : QuasiNewtonMinimizer D f)
    (A : ScaledQuasiNewtonSetup (gradient f) D) (k : ℕ)
    (hDescent : IsDescentDirectionAt f (A.x k) (-(A.BInv k (gradient f (A.x k)))))
    (hmin : IsMinOn (LineSearch.profile f (A.x k) (-(A.BInv k (gradient f (A.x k)))))
      (Set.Ioi 0) (A.α k))
    (hpos : 0 < A.α k) :
    A.x (k + 1) - A.x k ≠ 0 ∧
      inner ℝ (A.x (k + 1) - A.x k) (gradient f (A.x (k + 1))) = 0 := by
  let d := -(A.BInv k (gradient f (A.x k)))
  have hx : A.x (k + 1) = A.x k + A.α k • d := by
    simp only [A.update k, d, smul_neg, sub_eq_add_neg]
  have hd : d ≠ 0 := by
    intro he
    change inner ℝ (gradient f (A.x k)) d < 0 at hDescent
    simp [he] at hDescent
  have he : A.x (k + 1) - A.x k = A.α k • d := by rw [hx, add_sub_cancel_left]
  refine ⟨he ▸ smul_ne_zero hpos.ne' hd, ?_⟩
  have hloc : IsLocalMin (LineSearch.profile f (A.x k) d) (A.α k) :=
    hmin.isLocalMin (Ioi_mem_nhds hpos)
  have hdiff : DifferentiableAt ℝ f (A.x k + A.α k • d) :=
    hx ▸ h.differentiable (A.iterates_mem (k + 1))
  have hray : HasDerivAt (fun t : ℝ ↦ A.x k + t • d) d (A.α k) := by
    simpa using ((hasDerivAt_id' (A.α k)).smul_const d).const_add (A.x k)
  have hder : HasDerivAt (LineSearch.profile f (A.x k) d)
      (inner ℝ (gradient f (A.x k + A.α k • d)) d) (A.α k) :=
    by
      change HasDerivAt (f ∘ fun t : ℝ ↦ A.x k + t • d) _ (A.α k)
      exact hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt (A.α k) hray
  rw [he, hx, real_inner_smul_left, real_inner_comm, hloc.hasDerivAt_eq_zero hder, mul_zero]

/-- The line-search-independent superlinear implication of Theorem 5.4.4
for the gradient, using only clauses (a) and (b) of Assumption 5.4.2. -/
theorem QuasiNewtonMinimizer.superlinear_of_stepsizes
    {D : Set Point} {f : Point → ℝ} (h : QuasiNewtonMinimizer D f)
    (A : ScaledQuasiNewtonSetup (gradient f) D)
    (hx : Tendsto A.x atTop (𝓝 h.xStar))
    (herr : Tendsto (quasiNewtonSecantErrorRatio (gradient f) h.xStar A.B A.x)
      atTop (𝓝 0)) (hα : Tendsto A.α atTop (𝓝 1)) :
    HasQSuperlinearConvergenceTo A.x h.xStar := by
  obtain ⟨c, hc, hl⟩ := h.coercive
  refine ⟨hx, ?_⟩
  change Tendsto (fun k ↦ ‖A.x (k + 1) - h.xStar‖ / ‖A.x k - h.xStar‖ ^ (1 : ℝ)) atTop (𝓝 0)
  simp only [Real.rpow_one]
  exact QuasiNewton.tendsto_error_ratio_of_scaled_secant (B := A.B) (α := A.α)
    h.strictGradient.hasFDerivAt h.gradient_eq_zero hx hc (QuasiNewton.lower_bound_of_quadratic hl)
    (.of_forall (map_step_eq_neg_stepsize_smul_image (gradient f) A)) herr hα

/-- The exact search hypotheses of Theorem 5.4.7. The matrix condition is
the symmetric positive definiteness of the Euclidean representation. -/
structure ExactScaledQuasiNewtonSearch
    {D : Set Point} {f : Point → ℝ} (A : ScaledQuasiNewtonSetup (gradient f) D)
    (z : Point) : Prop where
  posDef : ∀ k, (A.matrix k).PosDef
  avoids : ∀ k, A.x k ≠ z
  positive : ∀ k, 0 < A.α k
  exactSearch : ∀ k, IsMinOn
    (LineSearch.profile f (A.x k) (-(A.BInv k (gradient f (A.x k))))) (Set.Ioi 0) (A.α k)

/-- Sun–Yuan, Theorem 5.4.7, equations (5.4.24)–(5.4.28). -/
theorem scaledQuasiNewton_stepsizes_tendsto_one_of_secantErrorRatio_tendsto_zero
    {D : Set Point} (f : Point → ℝ) (h : QuasiNewtonMinimizer D f)
    (A : ScaledQuasiNewtonSetup (gradient f) D)
    (hs : ExactScaledQuasiNewtonSearch A h.xStar)
    (hx : Tendsto A.x atTop (𝓝 h.xStar))
    (herr : Tendsto (quasiNewtonSecantErrorRatio (gradient f) h.xStar A.B A.x)
      atTop (𝓝 0)) : Tendsto A.α atTop (𝓝 1) := by
  obtain ⟨c, hc, hl⟩ := h.coercive
  have spec (k : ℕ) := exactSearch_step_spec h A k
    (A.descent_of_posDef k (hs.posDef k) (A.ne_zero_of_ne_limit hx k (hs.avoids k)))
    (hs.exactSearch k) (hs.positive k)
  exact QuasiNewton.tendsto_one_of_orthogonal_secant (B := A.B) h.strictGradient hx hc hl
    (.of_forall fun k ↦ (spec k).1)
    (.of_forall (map_step_eq_neg_stepsize_smul_image (gradient f) A))
    (.of_forall fun k ↦ (spec k).2) herr

/-- Sun–Yuan, Theorem 5.4.7, conclusion for the iterates. Stationarity is
given by `QuasiNewtonMinimizer.gradient_eq_zero`. -/
theorem scaledQuasiNewton_qsuperlinear_of_secantErrorRatio_tendsto_zero
    {D : Set Point} (f : Point → ℝ) (h : QuasiNewtonMinimizer D f)
    (A : ScaledQuasiNewtonSetup (gradient f) D)
    (hs : ExactScaledQuasiNewtonSearch A h.xStar)
    (hx : Tendsto A.x atTop (𝓝 h.xStar))
    (herr : Tendsto (quasiNewtonSecantErrorRatio (gradient f) h.xStar A.B A.x)
      atTop (𝓝 0)) : HasQSuperlinearConvergenceTo A.x h.xStar :=
  h.superlinear_of_stepsizes A hx herr
    (scaledQuasiNewton_stepsizes_tendsto_one_of_secantErrorRatio_tendsto_zero f h A hs hx herr)

end Chapter05Theorem547
