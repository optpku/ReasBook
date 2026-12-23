/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Proposition_1_9_11

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section
open Filter

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/- Proposition 4.1.13 lies in the cubic-regularized quadratic / scalar-duality domain.

Sampled owner declarations:
* `cubicRegularizedQuadraticObjective` in `Theorem_4_1_11`, the chapter owner of the primal cubic
  model;
* `cubicRegularizedQuadraticDualFunction` and `cubicRegularizedQuadraticDualDomain` in
  `Theorem_4_1_11`, the chapter owners of the scalar dual value and its effective domain;
* `cubicRegularizedQuadraticScalarDualFunction_eq_sInf_quadratic` in `Proposition_4_1_8`, the
  bridge that eliminates the slack variable and reduces the dual value to the shifted quadratic
  subproblem;
* `Matrix.leastEigenvalue` and the notation `λ_min(H)` in `Definition_4_1_6`, the chapter owner
  for the least-eigenvalue quantity of a real matrix;
* `Nesterov.quadraticObjective` in `Chap01/Definition_1_9_1`, the owner of the shifted quadratic
  `h ↦ ⟪g, h⟫ + (1 / 2) ⟪(H + λ I) h, h⟫`.

Best owner abstraction:
* source-facing: the first-order optimality identity and primal-minimizer statement attached to a
  dual maximizer `λ*`;
* core/canonical: `cubicRegularizedQuadraticObjective`, `cubicRegularizedQuadraticDualFunction`,
  `cubicRegularizedQuadraticDualDomain`, the shifted quadratic `Nesterov.quadraticObjective 0 g
  (H + λ • I)`, and the spectral interior condition `-λ_min(H) < λ`;
* bridge/view: the explicit resolvent point `-((H + λ I)⁻¹).mulVec g`.

Primitive data:
* `g`, `H`, `M`, the symmetry hypothesis `H.IsSymm`, and the shifted matrix `H + λ I`;
* dual optimality on `cubicRegularizedQuadraticDualDomain g H M ∩ Set.Ici (0 : ℝ)`.

Derived API:
* the explicit resolvent point above;
* the norm identity `‖h*‖ = (2 / M) λ*`;
* the global primal minimizer statement for that same `h*`.

Source/core/bridge triage:
* source-facing: the two textbook consequences for a dual maximizer `λ*`;
* core/canonical: the existing objective/dual owner family from `Theorem_4_1_11`;
* bridge/view: the resolvent formula expressing the source point as `-A⁻¹ g`.

This file therefore stays at the theorem layer and does not introduce a second local owner for the
dual problem or the shifted quadratic subproblem. -/

section

variable (g : EuclideanSpace ℝ (Fin n)) (H : Matrix (Fin n) (Fin n) ℝ) (M : ℝ)

local notation "Dplus" => cubicRegularizedQuadraticDualDomain g H M ∩ Set.Ici (0 : ℝ)
local notation "A" lam => H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
local notation "resolvent" lam => WithLp.toLp 2 (-Matrix.mulVec ((A lam)⁻¹) g)
local notation "penalty" =>
  fun lam : ℝ ↦ (2 / (3 * M ^ (2 : ℕ)) : ℝ) * |lam| ^ (3 : ℕ)

include g H M

variable {lamStar : ℝ}
variable (hM : 0 < M) (hH : H.IsSymm)
variable (hmax : IsMaxOn (cubicRegularizedQuadraticDualFunction g H M) Dplus lamStar)
variable (hlam : -λ_min(H) < lamStar)

omit g M in
/-- Helper for Proposition 4.1.13: the interior spectral condition makes the shifted Hessian
positive definite. -/
lemma shifted_hessian_posDef_of_interior
    {lam : ℝ} (hH : H.IsSymm) (hlam : -λ_min(H) < lam) :
    (A lam).PosDef := by
  classical
  have hShiftHerm : (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    -- Turn the real symmetric shifted Hessian into the Hermitian object required by the spectral
    -- positivity API.
    simpa [Matrix.IsHermitian, Matrix.IsSymm, add_comm] using
      hH.add ((Matrix.isSymm_one : (1 : Matrix (Fin n) (Fin n) ℝ).IsSymm).smul lam)
  refine hShiftHerm.posDef_iff_eigenvalues_pos.mpr ?_
  intro i
  have hμ :
      hShiftHerm.eigenvalues i ∈
        spectrum ℝ (H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    hShiftHerm.eigenvalues_mem_spectrum_real i
  have hshift : hShiftHerm.eigenvalues i - lam ∈ spectrum ℝ H := by
    -- Translate the shifted-spectrum membership back to the original Hessian by subtracting the
    -- scalar shift.
    exact (spectrum.add_mem_add_iff
      (a := H) (r := hShiftHerm.eigenvalues i - lam) (s := lam)).mp <|
        by
          simpa [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_assoc, add_left_comm,
            add_comm] using hμ
  have hmin_le : λ_min(H) ≤ hShiftHerm.eigenvalues i - lam := by
    -- The least eigenvalue is the infimum of the real spectrum, so it is bounded above by every
    -- spectral value.
    exact csInf_le H.finite_real_spectrum.bddBelow hshift
  linarith

/-- Helper for Proposition 4.1.13: the resolvent is the global minimizer of the shifted
quadratic owner. -/
lemma resolvent_isMinOn_shiftedQuadratic
    {lam : ℝ} (hH : H.IsSymm) (hlam : -λ_min(H) < lam) :
    IsMinOn (Nesterov.quadraticObjective 0 g (A lam)) Set.univ (resolvent lam) := by
  let problem : UnconstrainedQuadraticMinimizationProblem n :=
    { α := 0
      a := g
      «A» := H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
      posDef := shifted_hessian_posDef_of_interior H hH hlam }
  -- Package the shifted quadratic into the Chapter 1 owner and reuse its canonical minimizer
  -- theorem, then rewrite the owner minimizer to the displayed resolvent point.
  simpa [problem, UnconstrainedQuadraticMinimizationProblem.minimizer, Matrix.toLpLin_apply] using!
    (UnconstrainedQuadraticMinimizationProblem.minimizer_isMinOn problem)

/-- Helper for Proposition 4.1.13: imposing the tight slack `τ = ‖h‖²` turns the scalar
Lagrangian back into the primal cubic objective. -/
lemma scalarLagrangian_at_norm_sq_eq_objective
    (h : E) (lam : ℝ) :
    cubicRegularizedQuadraticScalarLagrangian g H M h (‖h‖ ^ (2 : ℕ)) lam =
      cubicRegularizedQuadraticObjective g H M h := by
  have hpow : ((‖h‖ ^ (2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) = ‖h‖ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg h) 2 (3 / 2 : ℝ)]
    norm_num
  -- At tight slack, the multiplier term vanishes and only the primal cubic objective remains.
  rw [cubicRegularizedQuadraticScalarLagrangian, cubicRegularizedQuadraticObjective_apply]
  have hlin :
      lam * ((1 / 2 : ℝ) * ‖h‖ ^ (2 : ℕ) - (1 / 2 : ℝ) * ‖h‖ ^ (2 : ℕ)) = 0 := by
    ring
  rw [hlin]
  simp [hpow]

/-- Helper for Proposition 4.1.13: at an interior multiplier, the resolvent point and the slack
minimizer solve the epigraph Lagrangian subproblem. -/
lemma resolventTauCertificate_mem_lagrangianMinimizers
    {lam : ℝ} (hM : 0 < M) (hH : H.IsSymm) (hlam : -λ_min(H) < lam) :
    (resolvent lam, cubicRegularizedQuadraticTauMinimizer M lam) ∈
      (cubicRegularizedQuadraticEpigraphProblem g H M).lagrangianMinimizers
        (EuclideanSpace.single 0 lam) := by
  -- Split the packaged Lagrangian into the shifted quadratic term and the scalar `τ`-term.
  rw [LagrangianProblem.mem_lagrangianMinimizers_iff, isMinOn_univ_iff]
  intro y
  have hquad_le :
      Nesterov.quadraticObjective 0 g (A lam) (resolvent lam) ≤
        Nesterov.quadraticObjective 0 g (A lam) y.1 := by
    exact (isMinOn_univ_iff.mp
      (resolvent_isMinOn_shiftedQuadratic (g := g) (H := H) (M := M) hH hlam)) y.1
  have htau_le :
      (M / 6 : ℝ) * |cubicRegularizedQuadraticTauMinimizer M lam| ^ (3 / 2 : ℝ) -
          (lam / 2 : ℝ) * cubicRegularizedQuadraticTauMinimizer M lam ≤
        (M / 6 : ℝ) * |y.2| ^ (3 / 2 : ℝ) - (lam / 2 : ℝ) * y.2 := by
    exact (isMinOn_univ_iff.mp (cubicRegularizedQuadraticTauMinimizer_isMinOn M hM lam)) y.2
  have hsum :
      Nesterov.quadraticObjective 0 g (A lam) (resolvent lam) +
          ((M / 6 : ℝ) * |cubicRegularizedQuadraticTauMinimizer M lam| ^ (3 / 2 : ℝ) -
            (lam / 2 : ℝ) * cubicRegularizedQuadraticTauMinimizer M lam) ≤
        Nesterov.quadraticObjective 0 g (A lam) y.1 +
          ((M / 6 : ℝ) * |y.2| ^ (3 / 2 : ℝ) - (lam / 2 : ℝ) * y.2) :=
    add_le_add hquad_le htau_le
  -- Reassemble the two one-variable minima into the packaged Lagrangian inequality.
  rcases y with ⟨_, _⟩
  simpa only [cubicRegularizedQuadraticEpigraphProblem_lagrangian_eq,
    cubicRegularizedQuadraticScalarLagrangian_eq_shiftedQuadratic_add_tau_term] using hsum

/-- Helper for Proposition 4.1.13: the scalar dual value at an interior multiplier is the shifted
quadratic value at the resolvent minus the explicit cubic penalty. -/
lemma dualFunction_eq_resolventValue_of_interior
    {lam : ℝ} (hM : 0 < M) (hH : H.IsSymm) (hlam : -λ_min(H) < lam) :
    cubicRegularizedQuadraticDualFunction g H M lam =
      ((Nesterov.quadraticObjective 0 g (A lam) (resolvent lam) - penalty lam : ℝ) : EReal) := by
  let τ := cubicRegularizedQuadraticTauMinimizer M lam
  have hx :
      (resolvent lam, τ) ∈
        (cubicRegularizedQuadraticEpigraphProblem g H M).lagrangianMinimizers
          (EuclideanSpace.single 0 lam) := by
    simpa [τ] using
      resolventTauCertificate_mem_lagrangianMinimizers (g := g)
        (hM := hM) (hH := hH) (hlam := hlam)
  -- Evaluate the epigraph dual owner at the explicit interior Lagrangian minimizer.
  calc
    cubicRegularizedQuadraticDualFunction g H M lam =
        (cubicRegularizedQuadraticEpigraphProblem g H M).dualFunction
          (EuclideanSpace.single 0 lam) := by
            rw [cubicRegularizedQuadraticDualFunction_eq_epigraphProblem_dualFunction]
    _ = ((cubicRegularizedQuadraticEpigraphProblem g H M).lagrangian
          (resolvent lam, τ) (EuclideanSpace.single 0 lam) : EReal) := by
            simpa using
              (cubicRegularizedQuadraticEpigraphProblem g H M).dualFunction_eq_lagrangian hx
    _ = (cubicRegularizedQuadraticScalarLagrangian g H M (resolvent lam) τ lam : EReal) := by
          exact congrArg (fun t : ℝ ↦ (t : EReal))
            (cubicRegularizedQuadraticEpigraphProblem_lagrangian_eq g H M
              (resolvent lam) τ lam)
    _ = ((Nesterov.quadraticObjective 0 g (A lam) (resolvent lam) +
            ((M / 6 : ℝ) * |τ| ^ (3 / 2 : ℝ) - (lam / 2 : ℝ) * τ) : ℝ) : EReal) := by
          exact congrArg (fun t : ℝ ↦ (t : EReal))
            (cubicRegularizedQuadraticScalarLagrangian_eq_shiftedQuadratic_add_tau_term
              g H M (resolvent lam) τ lam)
    _ = ((Nesterov.quadraticObjective 0 g (A lam) (resolvent lam) - penalty lam : ℝ) : EReal) := by
          refine congrArg (fun t : ℝ ↦ (t : EReal)) ?_
          rw [cubicRegularizedQuadraticTauObjective_eq_minValue_at_minimizer M lam hM]
          ring

/-- Helper for Proposition 4.1.13: changing the scalar shift from `lam` to `μ` adds exactly
`((μ - lam) / 2) ‖h‖²` to the quadratic objective at a fixed point `h`. -/
lemma quadraticObjective_shift_parameter_eq
    (h : E) (lam μ : ℝ) :
    Nesterov.quadraticObjective 0 g (A μ) h =
      Nesterov.quadraticObjective 0 g (A lam) h + ((μ - lam) / 2 : ℝ) * ‖h‖ ^ (2 : ℕ) := by
  -- Expand both shifted quadratics and isolate the identity-matrix contribution.
  rw [quadraticObjective_zero_eq_dotProduct, quadraticObjective_zero_eq_dotProduct]
  have hnorm : dotProduct h h = ‖h‖ ^ (2 : ℕ) := by
    have hdot := (EuclideanSpace.inner_eq_star_dotProduct h h).symm
    simp at hdot
    exact hdot
  simp [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hnorm, add_assoc,
    add_left_comm, add_comm, sub_eq_add_neg, mul_add]
  ring

/-- Helper for Proposition 4.1.13: the resolvent depends continuously on the scalar multiplier at
every interior point where the shifted Hessian is invertible. -/
lemma resolvent_continuousAt
    (hH : H.IsSymm) (hlam : -λ_min(H) < lamStar) :
    ContinuousAt (fun lam : ℝ ↦ resolvent lam) lamStar := by
  let shift : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun lam : ℝ ↦ H + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hdet_ne : (A lamStar).det ≠ 0 := by
    -- The interior spectral hypothesis puts the shifted Hessian in the positive-definite region,
    -- so its determinant is strictly positive.
    exact (shifted_hessian_posDef_of_interior (H := H) hH hlam).det_pos.ne'
  have hshift :
      ContinuousAt shift lamStar := by
    -- The shifted Hessian path is affine in the scalar parameter.
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hRingInv :
      ContinuousAt Ring.inverse (shift lamStar).det := by
    -- Over `ℝ`, continuity of `Ring.inverse` at a nonzero point is the usual inverse continuity.
    simpa [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ hdet_ne : ContinuousAt (fun x : ℝ ↦ x⁻¹) (shift lamStar).det)
  have hInv :
      ContinuousAt (fun lam : ℝ ↦ (shift lam)⁻¹) lamStar := by
    -- Compose matrix inversion continuity at the base matrix with the affine shifted-Hessian path.
    have hInvAt : ContinuousAt Inv.inv (shift lamStar) := by
      simpa [shift] using continuousAt_matrix_inv (shift lamStar) hRingInv
    have hInvBase :
        ContinuousAt (Inv.inv ∘ shift) lamStar := by
      exact hInvAt.comp_of_eq hshift rfl
    simpa [Function.comp] using! hInvBase
  let gFun : Fin n → ℝ := fun i : Fin n ↦ g i
  have hmulVec :
      Continuous
        (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ Matrix.mulVec p.1 p.2) := by
    -- `mulVec` is jointly continuous in the matrix and vector entries.
    simpa using
      (continuous_fst.matrix_mulVec continuous_snd)
  have hMul :
      ContinuousAt (fun lam : ℝ ↦ Matrix.mulVec ((shift lam)⁻¹) gFun) lamStar := by
    -- Freeze the vector `g` and compose the joint `mulVec` continuity with the inverse matrix
    -- path.
    exact hmulVec.continuousAt.comp (hInv.prodMk continuousAt_const)
  -- Route correction: use the matrix continuity API directly instead of coordinatewise transport.
  change
    ContinuousAt
      (fun lam : ℝ ↦ WithLp.toLp 2 (-Matrix.mulVec ((shift lam)⁻¹) gFun)) lamStar
  simpa [shift, gFun] using!
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.comp hMul.neg)

/-- Helper for Proposition 4.1.13: dual maximality forces the resolvent norm square at any other
interior nonnegative multiplier `μ` to be controlled by the explicit cubic penalty increment. -/
lemma dualMaximizer_controls_resolventNormSq
    (hM : 0 < M) (hH : H.IsSymm)
    (hmax : IsMaxOn (cubicRegularizedQuadraticDualFunction g H M) Dplus lamStar)
    (hlam : -λ_min(H) < lamStar)
    {μ : ℝ} (hμ_nonneg : 0 ≤ μ) (hμ_int : -λ_min(H) < μ) :
    ((μ - lamStar) / 2 : ℝ) * ‖resolvent μ‖ ^ (2 : ℕ) ≤ penalty μ - penalty lamStar := by
  have hμ_mem : μ ∈ Dplus := by
    constructor
    · -- The interior resolvent formula shows that the dual value at `μ` is finite, hence `μ`
      -- lies in the dual domain.
      rw [mem_cubicRegularizedQuadraticDualDomain_iff]
      rw [dualFunction_eq_resolventValue_of_interior (g := g)
        (M := M) (H := H) (lam := μ) hM hH hμ_int]
      exact EReal.bot_lt_coe _
    · exact hμ_nonneg
  have hmax' := hmax
  rw [isMaxOn_iff] at hmax'
  have hdual_le :
      cubicRegularizedQuadraticDualFunction g H M μ ≤
        cubicRegularizedQuadraticDualFunction g H M lamStar :=
    hmax' μ hμ_mem
  have hvalue_le :
      Nesterov.quadraticObjective 0 g (A μ) (resolvent μ) - penalty μ ≤
        Nesterov.quadraticObjective 0 g (A lamStar) (resolvent lamStar) - penalty lamStar := by
    -- Rewrite both dual values through the explicit interior resolvent formula and compare in `ℝ`.
    rw [dualFunction_eq_resolventValue_of_interior (g := g)
      (M := M) (H := H) (lam := μ) hM hH hμ_int,
      dualFunction_eq_resolventValue_of_interior (g := g)
      (M := M) (H := H) (lam := lamStar) hM hH hlam] at hdual_le
    exact EReal.coe_le_coe_iff.mp hdual_le
  have hmin_lamStar :
      Nesterov.quadraticObjective 0 g (A lamStar) (resolvent lamStar) ≤
        Nesterov.quadraticObjective 0 g (A lamStar) (resolvent μ) := by
    -- At the maximizing multiplier `λ*`, the owner-level shifted quadratic is minimized by the
    -- corresponding resolvent point.
    exact (isMinOn_univ_iff.mp
      (resolvent_isMinOn_shiftedQuadratic (g := g) (H := H) (M := M) hH hlam))
      (resolvent μ)
  have hcompare :
      Nesterov.quadraticObjective 0 g (A μ) (resolvent μ) - penalty μ ≤
        Nesterov.quadraticObjective 0 g (A lamStar) (resolvent μ) - penalty lamStar := by
    exact le_trans hvalue_le (sub_le_sub_right hmin_lamStar _)
  have hshift :
      Nesterov.quadraticObjective 0 g (A μ) (resolvent μ) =
        Nesterov.quadraticObjective 0 g (A lamStar) (resolvent μ) +
          ((μ - lamStar) / 2 : ℝ) * ‖resolvent μ‖ ^ (2 : ℕ) :=
    quadraticObjective_shift_parameter_eq
      (g := g) (H := H) (M := M) (h := resolvent μ) lamStar μ
  -- After rewriting the shifted quadratic, only a scalar rearrangement remains.
  rw [hshift] at hcompare
  linarith

/-- Comparing against the zero multiplier excludes a negative maximizing
multiplier, even though `IsMaxOn` alone does not assert membership. -/
private lemma dual_interior_nonneg
    (hM : 0 < M) (hH : H.IsSymm)
    (hmax : IsMaxOn (cubicRegularizedQuadraticDualFunction g H M) Dplus lamStar)
    (hlam : -λ_min(H) < lamStar) : 0 ≤ lamStar := by
  by_contra! hn
  have h := dualMaximizer_controls_resolventNormSq g H M hM hH hmax hlam
    (μ := 0) le_rfl (hlam.trans hn)
  have hpos : 0 < penalty lamStar := by
    dsimp only
    have := hn.ne
    positivity
  have hzero : penalty 0 = 0 := by simp
  rw [hzero] at h
  exact (sub_neg.mpr (show (0 : ℝ) < penalty lamStar from hpos)).not_ge
    (le_trans (mul_nonneg (by linarith) (sq_nonneg _)) h)

/-- Proposition 4.1.13: if `λ*` maximizes the dual function `ψ` over `dom ψ ∩ ℝ₊` and the
shifted symmetric Hessian lies in the interior region `λ* > -λ_min(H)`, then the
scalar first-order optimality condition holds:
`‖-(H + λ* I)⁻¹ g‖ = (2 / M) λ*`. -/
theorem cubicRegularizedQuadratic_resolvent_norm_eq_of_dualMaximizer
    (hM : 0 < M) (hH : H.IsSymm)
    (hmax : IsMaxOn (cubicRegularizedQuadraticDualFunction g H M) Dplus lamStar)
    (hlam : -λ_min(H) < lamStar)
    : ‖resolvent lamStar‖ = (2 / M : ℝ) * lamStar := by
  have hl : 0 ≤ lamStar := dual_interior_nonneg g H M hM hH hmax hlam
  let c : ℝ := 2 / (3 * M ^ 2)
  let D := fun t : ℝ => ‖resolvent t‖ ^ 2 / 2 -
    c * (t ^ 2 + t * lamStar + lamStar ^ 2)
  have hD : ContinuousAt D lamStar := by
    have hr := resolvent_continuousAt g H M hH hlam
    exact (hr.norm.pow 2 |>.div_const 2).sub
      (continuousAt_const.mul (((continuousAt_id.pow 2).add
        (continuousAt_id.mul continuousAt_const)).add continuousAt_const))
  have hsign (t : ℝ) (ht : 0 ≤ t) (hi : -λ_min(H) < t) : (t - lamStar) * D t ≤ 0 := by
    have h := dualMaximizer_controls_resolventNormSq g H M hM hH hmax hlam ht hi
    dsimp only [D, c]
    dsimp only at h
    rw [abs_of_nonneg hl, abs_of_nonneg ht] at h
    linarith only [h]
  have hle : D lamStar ≤ 0 := by
    refine le_of_tendsto (hD.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi lamStar))) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hlt : lamStar < t := ht
    exact nonpos_of_mul_nonpos_right (hsign t (hl.trans hlt.le) (hlam.trans hlt))
      (sub_pos.mpr hlt)
  have hge : 0 ≤ D lamStar := by
    rcases hl.eq_or_lt with h | h
    · subst lamStar
      simp [D] <;> positivity
    refine ge_of_tendsto (hD.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio lamStar))) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlam)] with t ht hp hi
    by_contra! hn
    exact (hsign t hp.le hi).not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr ht) hn)
  have hs : ‖resolvent lamStar‖ ^ 2 = ((2 / M : ℝ) * lamStar) ^ 2 := by
    have he := le_antisymm hle hge
    dsimp only [D, c] at he
    field_simp at he ⊢
    linarith only [he]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hs

-- Proof sketch: minimize the quadratic `h`-subproblem in the Lagrangian at the maximizing
-- multiplier `λ*`; the symmetry and spectral-interior hypotheses place `H + λ* I` in the
-- positive-definite quadratic region, so the unique minimizer is `-(H + λ* I)⁻¹ g`. Then
-- combine strong duality at `λ*` with the first-order condition from
-- `cubicRegularizedQuadratic_resolvent_norm_eq_of_dualMaximizer` to conclude that this resolvent
-- point globally minimizes the primal cubic-regularized quadratic objective.
/-- Under the hypotheses of Proposition 4.1.13, the corresponding resolvent point
`-(H + λ* I)⁻¹ g` is a global minimizer of the primal cubic-regularized quadratic objective. -/
theorem cubicRegularizedQuadratic_resolvent_isMinimizer_of_dualMaximizer
    (hM : 0 < M) (hH : H.IsSymm)
    (hmax : IsMaxOn (cubicRegularizedQuadraticDualFunction g H M) Dplus lamStar)
    (hlam : -λ_min(H) < lamStar)
    :
    IsMinOn (cubicRegularizedQuadraticObjective g H M) Set.univ
      (resolvent lamStar) := by
  -- Compare the shifted quadratic terms at the resolvent and at an arbitrary point `h`.
  rw [isMinOn_univ_iff]
  intro h
  have hlam_nonneg : 0 ≤ lamStar := by
    exact dual_interior_nonneg g H M hM hH hmax hlam
  let τStar := cubicRegularizedQuadraticTauMinimizer M lamStar
  have hq :
      Nesterov.quadraticObjective 0 g (A lamStar) (resolvent lamStar) ≤
        Nesterov.quadraticObjective 0 g (A lamStar) h := by
    exact (isMinOn_univ_iff.mp
      (resolvent_isMinOn_shiftedQuadratic (g := g) (H := H) (M := M) hH hlam)) h
  have hτ :
      (M / 6 : ℝ) * |τStar| ^ (3 / 2 : ℝ) - (lamStar / 2 : ℝ) * τStar ≤
        (M / 6 : ℝ) * |‖h‖ ^ (2 : ℕ)| ^ (3 / 2 : ℝ) -
          (lamStar / 2 : ℝ) * (‖h‖ ^ (2 : ℕ)) := by
    exact (isMinOn_univ_iff.mp (cubicRegularizedQuadraticTauMinimizer_isMinOn M hM lamStar))
      (‖h‖ ^ (2 : ℕ))
  have hsum :
      cubicRegularizedQuadraticScalarLagrangian g H M (resolvent lamStar) τStar lamStar ≤
        cubicRegularizedQuadraticScalarLagrangian g H M h (‖h‖ ^ (2 : ℕ)) lamStar := by
    -- Add the quadratic optimality inequality and the scalar slack optimality inequality.
    rw [cubicRegularizedQuadraticScalarLagrangian_eq_shiftedQuadratic_add_tau_term,
      cubicRegularizedQuadraticScalarLagrangian_eq_shiftedQuadratic_add_tau_term]
    exact add_le_add hq hτ
  have hτStar_eq :
      τStar = ‖resolvent lamStar‖ ^ (2 : ℕ) := by
    -- The norm identity from the first theorem makes the slack minimizer tight at the resolvent.
    have hnorm :
        ‖resolvent lamStar‖ = (2 / M : ℝ) * lamStar :=
      cubicRegularizedQuadratic_resolvent_norm_eq_of_dualMaximizer
        g H M hM hH hmax hlam
    calc
      τStar = ((2 / M : ℝ) * lamStar) ^ (2 : ℕ) := by
        dsimp [τStar]
        rw [cubicRegularizedQuadraticTauMinimizer_def, abs_of_nonneg hlam_nonneg]
        field_simp [hM.ne']
        ring
      _ = ‖resolvent lamStar‖ ^ (2 : ℕ) := by
        rw [← hnorm]
  -- Rewrite both scalar Lagrangian values at tight slack and recover the primal objective.
  calc
    cubicRegularizedQuadraticObjective g H M (resolvent lamStar)
        = cubicRegularizedQuadraticScalarLagrangian g H M (resolvent lamStar) τStar lamStar := by
            rw [hτStar_eq]
            symm
            exact scalarLagrangian_at_norm_sq_eq_objective
              (g := g) (H := H) (M := M) (resolvent lamStar) lamStar
    _ ≤ cubicRegularizedQuadraticScalarLagrangian g H M h (‖h‖ ^ (2 : ℕ)) lamStar := hsum
    _ = cubicRegularizedQuadraticObjective g H M h := by
          exact scalarLagrangian_at_norm_sq_eq_objective
            (g := g) (H := H) (M := M) h lamStar

end
