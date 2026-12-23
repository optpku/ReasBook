/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.Subgradient.BarrierEstimate
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Corollary_5_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_57
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Lemma_7_10

/-! # Dual barrier subgradient method, Theorem 7.3.1

We use Algorithm 7.12 and the gap from Definition 7.57. The assumption
on the local step is strict because the real-valued ω* is defined below
one. Formula (7.3.16) places both terms under the square root.
-/

open scoped BigOperators ConstrainedArgmin DikinEllipsoidNotation Gradient HessianDualLocalNorm
  HessianLocalNorm

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A run of (7.3.14). This formulation records just the maximizers
actually used by the algorithm. It permits an objective such as log ψ
whose supporting inequalities are only known on the feasible domain. -/
structure BarrierSubgradientRun (P : Set E) where
  F : E → ℝ
  iterate : ℕ → P
  subgradient : P → E
  stepSize : ℕ → {t : ℝ // 0 < t}
  beta : ℕ → {b : ℝ // 0 < b}
  dualIterate : ℕ → StrongDual ℝ E
  dualIterate_zero : dualIterate 0 = 0
  update : ∀ i, dualIterate (i + 1) = dualIterate i + (stepSize i : ℝ) •
    InnerProductSpace.toDualMap ℝ E (subgradient (iterate i))
  active : ∀ i, (iterate i : E) ∈ Argmaxβ P F (beta i) (dualIterate i)
  antitone_pairing : ∀ i, inner ℝ (subgradient (iterate i)) ((iterate i : E) - iterate 0) ≤
    inner ℝ (subgradient (iterate 0)) ((iterate i : E) - iterate 0)

namespace BarrierSubgradientRun

variable {P : Set E} (method : BarrierSubgradientRun P)

instance : CoeFun (BarrierSubgradientRun P) (fun _ => ℕ → P) := ⟨iterate⟩

def dualSubgradient (x : P) : StrongDual ℝ E :=
  InnerProductSpace.toDualMap ℝ E (method.subgradient x)

def iterateSubgradient (i : ℕ) := method.subgradient (method i)

def gapFunction (k : ℕ) : P → ℝ :=
  barrierSubgradientGapFunction method method.iterateSubgradient
    (fun i => (method.stepSize i : ℝ)) k

def maximalGap (k : ℕ) : EReal :=
  barrierSubgradientMaximalGap method method.iterateSubgradient
    (fun i => (method.stepSize i : ℝ)) k

theorem dualIterate_succ_eq (i : ℕ) :
    method.dualIterate (i + 1) = method.dualIterate i +
      (method.stepSize i : ℝ) • method.dualSubgradient (method i) := method.update i

theorem initial_min : IsMinOn method.F P (method 0 : E) := by
  intro y hy
  have ha := ((argmaxBeta_iff_score P method.F _).mp (method.active 0)).2 y hy
  rw [method.dualIterate_zero] at ha
  simp only [ContinuousLinearMap.zero_apply, zero_sub, neg_le_neg_iff] at ha
  exact le_of_mul_le_mul_left ha (method.beta 0).2

/-- Helper for Theorem 7.14: evaluating the aggregated dual iterate at `v` gives the weighted sum
of dual-subgradient pairings through stage `k`. -/
private theorem dualIterate_apply_eq_weighted_sum
    (v : E) (k : ℕ) :
    method.dualIterate (k + 1) v =
      ∑ i ∈ Finset.range (k + 1),
        (method.stepSize i : ℝ) * method.dualSubgradient (method i) v := by
  induction k with
  | zero =>
      -- The first dual iterate is exactly the first weighted dual subgradient.
      rw [method.dualIterate_succ_eq, method.dualIterate_zero]
      simp
  | succ k ih =>
      -- The recursive update appends the `(k + 1)`-st weighted dual subgradient term.
      rw [method.dualIterate_succ_eq, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ih, Finset.sum_range_succ]
      simpa [Finset.sum_range_succ, smul_eq_mul, add_assoc, add_left_comm, add_comm]

/-- Helper for Theorem 7.14: the affine gap function is the aggregated dual functional
`y ↦ s_(k+1)(y - x₀)` minus the base-point correction coming from the iterates `x_i`. -/
private theorem aggregated_affine_gap_decomposition
    (k : ℕ) (y : P) :
    method.gapFunction k y =
      method.dualIterate (k + 1) ((y : E) - (method 0 : E)) -
        ∑ i ∈ Finset.range (k + 1),
          (method.stepSize i : ℝ) *
            method.dualSubgradient (method i) ((method i : E) - (method 0 : E)) := by
  -- Rewrite each affine summand relative to the base point `x₀ = method 0`.
  rw [gapFunction, barrierSubgradientGapFunction_apply]
  calc
    ∑ i ∈ Finset.range (k + 1),
        (method.stepSize i : ℝ) *
          inner ℝ (method.iterateSubgradient i) ((y : E) - (method i : E)) =
      ∑ i ∈ Finset.range (k + 1),
        ((method.stepSize i : ℝ) *
            method.dualSubgradient (method i) ((y : E) - (method 0 : E)) -
          (method.stepSize i : ℝ) *
            method.dualSubgradient (method i) ((method i : E) - (method 0 : E))) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        -- The dual subgradient is linear, so the displacement `y - x_i` splits as
        -- `(y - x₀) - (x_i - x₀)`.
        have hsplit :
            ((y : E) - (method i : E)) =
              ((y : E) - (method 0 : E)) - ((method i : E) - (method 0 : E)) := by
          abel
        rw [hsplit, inner_sub_right, mul_sub]
        rfl
    _ =
      (∑ i ∈ Finset.range (k + 1),
          (method.stepSize i : ℝ) *
            method.dualSubgradient (method i) ((y : E) - (method 0 : E))) -
        ∑ i ∈ Finset.range (k + 1),
          (method.stepSize i : ℝ) *
            method.dualSubgradient (method i) ((method i : E) - (method 0 : E)) := by
        rw [Finset.sum_sub_distrib]
    _ =
      method.dualIterate (k + 1) ((y : E) - (method 0 : E)) -
        ∑ i ∈ Finset.range (k + 1),
          (method.stepSize i : ℝ) *
            method.dualSubgradient (method i) ((method i : E) - (method 0 : E)) := by
        rw [← method.dualIterate_apply_eq_weighted_sum ((y : E) - (method 0 : E)) k]

/-- The barrier owner supplies Hessian positivity at every iterate of the method. -/
theorem iterate_hessian_isPositive
    [IsStandardSelfConcordantOn P method.F] (i : ℕ) :
    (hessian method.F (method i : E)).IsPositive :=
  (inferInstance : IsStandardSelfConcordantOn P method.F).hessian_isPositive (method i).2

/-- The accumulated barrier error term
`A_k = ∑_{i=0}^k β_i ω_* ((λ_i / β_i) ‖g_i‖*_(x_i))` for the actual Chapter 7 method data, where
`g_i` is the chosen subgradient at the iterate `x_i = method i`. The hypothesis `hω` records the
domain condition needed to evaluate `ω_*` at each stage. -/
def accumulatedOmegaStarError
    [IsStandardSelfConcordantOn P method.F]
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) fun i ↦
    let δi :=
      HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
        (method.iterate_hessian_isPositive i) (hH i)
        (method.dualSubgradient (method i))
    let τi : Set.Iio (1 : ℝ) := ⟨
      (method.stepSize i : ℝ) * δi / method.beta i,
      by
        have hlt : (method.stepSize i : ℝ) * δi < (method.beta i : ℝ) := by
          simpa [δi] using hω i
        exact (div_lt_iff₀ (method.beta i).2).2 (by simpa using hlt)⟩
    (method.beta i : ℝ) * selfConcordantOmegaStar τi

/-- Evaluating `method.accumulatedOmegaStarError hH hω k` gives the finite sum
`∑_{i=0}^k β_i ω_* ((λ_i / β_i) ‖g_i‖*_(x_i))` attached to the actual method data. -/
theorem accumulatedOmegaStarError_def
    [IsStandardSelfConcordantOn P method.F]
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (k : ℕ) :
    method.accumulatedOmegaStarError hH hω k =
      Finset.sum (Finset.range (k + 1)) fun i ↦
        let δi :=
          HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
            (method.iterate_hessian_isPositive i) (hH i)
            (method.dualSubgradient (method i))
        let τi : Set.Iio (1 : ℝ) := ⟨
          (method.stepSize i : ℝ) * δi / method.beta i,
          by
            exact
              (div_lt_iff₀ (method.beta i).2).2 (by
                simpa [δi] using hω i)⟩
        (method.beta i : ℝ) * selfConcordantOmegaStar τi :=
  rfl

/-- Helper for Theorem 7.14: an `EReal` upper bound for `method.maximalGap k` follows from a
pointwise real upper bound for `method.gapFunction k`. -/
private theorem maximalGap_le_of_gapFunction_bound
    (k : ℕ) {B : ℝ}
    (hB : ∀ y : P, method.gapFunction k y ≤ B) :
    method.maximalGap k ≤ (B : EReal) := by
  -- Rewrite the maximal-gap owner as the supremum of the gap-function image over `P`.
  rw [maximalGap, barrierSubgradientMaximalGap_def]
  refine sSup_le ?_
  rintro _ ⟨y, rfl⟩
  -- Each image point is controlled by the assumed real pointwise bound.
  have hy : (((method.gapFunction k y : ℝ) : EReal) ≤ (B : EReal)) := by
    exact_mod_cast hB y
  exact hy

private theorem uβ_value_at_iterate
    (i : ℕ) :
    Uβ P method.F (method 0 : E) (method.beta i) (method.dualIterate i) =
      method.dualIterate i ((method i : E) - (method 0 : E)) -
        (method.beta i : ℝ) * (method.F (method i : E) - method.F (method 0 : E)) := by
  exact supportFunctionApproximation_value_eq_of_memArgmax P method.F _ _
    (method.active i)

/-- Helper for Theorem 7.14: one Chapter 7 update step increases the corrected smoothed value by
at most the single-step `β_i ω_*` contribution. -/
private theorem regularized_value_increment_le_omegaStar_step
    (ν : NNReal)
    [IsSelfConcordantBarrierOnWith P ν method.F]
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (hβ_mono : ∀ i : ℕ, (method.beta i : ℝ) ≤ method.beta (i + 1))
    (i : ℕ) :
    let correctionPrefix : ℕ → ℝ := fun n ↦
      ∑ j ∈ Finset.range n,
        (method.stepSize j : ℝ) *
          method.dualSubgradient (method j) ((method j : E) - (method 0 : E))
    let δi :=
      HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
        (method.iterate_hessian_isPositive i) (hH i)
        (method.dualSubgradient (method i))
    let τi : Set.Iio (1 : ℝ) := ⟨
      (method.stepSize i : ℝ) * δi / method.beta i,
      by
        have hlt : (method.stepSize i : ℝ) * δi < (method.beta i : ℝ) := by
          simpa [δi] using hω i
        exact (div_lt_iff₀ (method.beta i).2).2 (by simpa using hlt)⟩
    Uβ P method.F (method 0 : E) (method.beta (i + 1)) (method.dualIterate (i + 1)) -
        correctionPrefix (i + 1) ≤
      Uβ P method.F (method 0 : E) (method.beta i) (method.dualIterate i) -
        correctionPrefix i +
        (method.beta i : ℝ) * selfConcordantOmegaStar τi := by
  intro correctionPrefix δi τi
  let g : StrongDual ℝ E := (method.stepSize i : ℝ) • method.dualSubgradient (method i)
  let hstd : IsStandardSelfConcordantOn P method.F := inferInstance
  let hstdInt : IsStandardSelfConcordantOn (interior P) method.F := by
    simpa [hstd.isOpen_domain.interior_eq] using hstd
  letI : IsStandardSelfConcordantOn (interior P) method.F := hstdInt
  have hP_int : P ⊆ interior P := by
    -- The barrier domain is open, so the support-function smoothing theorem can work over
    -- `interior P` without changing the feasible set.
    intro x hx
    simpa [hstd.isOpen_domain.interior_eq] using hx
  have hx_argmax :
      (method i : E) ∈ Argmaxβ P method.F (method.beta i) (method.dualIterate i) := by
    exact method.active i
  have hx_int : (method i : E) ∈ interior P := hP_int (method i).2
  have hPosInt : (hessian method.F (method i : E)).IsPositive :=
    (inferInstance : IsStandardSelfConcordantOn (interior P) method.F).hessian_isPositive hx_int
  have hg_eq :
      supportFunctionApproximationDualLocalNormAt
          (hatP := P) (Q := P) (F := method.F)
          (β := method.beta i) hx_argmax hP_int (hH i) g =
        (method.stepSize i : ℝ) * δi := by
    -- Positive homogeneity of the Chapter 5 dual local norm identifies the perturbation norm
    -- with the scalar step size times the stage-`i` local norm `δᵢ`.
    dsimp [supportFunctionApproximationDualLocalNormAt, g, δi]
    simpa [HessianDualLocalNorm.ofDetNeZero_def, dualLocalNorm_def, smul_eq_mul] using
      dualLocalNorm_smul_nonneg method.F (method i : E) hPosInt
        (hessian_isInvertible_of_det_ne_zero (hH i))
        (method.dualSubgradient (method i))
        (show 0 ≤ (method.stepSize i : ℝ) from (method.stepSize i).2.le)
  have hg :
      supportFunctionApproximationDualLocalNormAt
          (hatP := P) (Q := P) (F := method.F)
          (β := method.beta i) hx_argmax hP_int (hH i) g <
        (method.beta i : ℝ) := by
    -- Rewriting the perturbation norm by `hg_eq` reduces admissibility exactly to `hω i`.
    rw [hg_eq]
    simpa [δi] using hω i
  have hpenalty := sub_nonneg.mpr ((isMinOn_iff.mp method.initial_min)
    (method (i + 1) : E) (method (i + 1)).2)
  have hpen := mul_le_mul_of_nonneg_right (hβ_mono i) hpenalty
  have hh := supportFunctionApproximation_score_le P P method.F
    (method.beta i) hx_argmax hP_int hstd.convexOn.1 (hH i) hg
    (method (i + 1) : E) (method (i + 1)).2
  have hstep : (method.dualIterate i + g) (method (i + 1) : E) -
      (method.beta i : ℝ) * method.F (method (i + 1) : E) ≤
      method.dualIterate i (method i : E) - (method.beta i : ℝ) * method.F (method i : E) +
        g (method i : E) + (method.beta i : ℝ) * selfConcordantOmegaStar τi := by
    simpa only [supportFunctionApproximationOmegaStarUpperTermOfDetNeZero, hg_eq,
      selfConcordantOmegaStarArg, NNReal.coe_one, one_mul, τi] using hh
  have hprefix :
      correctionPrefix (i + 1) =
        correctionPrefix i +
          (method.stepSize i : ℝ) *
            method.dualSubgradient (method i) ((method i : E) - (method 0 : E)) := by
    -- Expanding the last correction term isolates the single step that cancels against the
    -- linear part of the `ω_*` upper model.
    simp [correctionPrefix, Finset.sum_range_succ]
  rw [hprefix]
  rw [method.uβ_value_at_iterate, method.uβ_value_at_iterate,
    method.dualIterate_succ_eq]
  dsimp only [g] at hstep
  simp only [map_sub, add_apply, smul_apply, smul_eq_mul] at hstep ⊢
  linarith only [hstep, hpen]

/-- Helper for Theorem 7.14: telescoping the one-step Chapter 7 estimate controls the corrected
smoothed value by the accumulated `ω_*` error sum `A_k`. -/
private theorem regularized_value_minus_correction_le_accumulated_omegaStar
    (ν : NNReal)
    [IsSelfConcordantBarrierOnWith P ν method.F]
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (hβ_mono : ∀ i : ℕ, (method.beta i : ℝ) ≤ method.beta (i + 1))
    (k : ℕ) :
    let correctionPrefix : ℕ → ℝ := fun n ↦
      ∑ j ∈ Finset.range n,
        (method.stepSize j : ℝ) *
          method.dualSubgradient (method j) ((method j : E) - (method 0 : E))
    Uβ P method.F (method 0 : E) (method.beta (k + 1)) (method.dualIterate (k + 1)) -
        correctionPrefix (k + 1) ≤
      method.accumulatedOmegaStarError hH hω k := by
  intro correctionPrefix
  let Φ := fun i => Uβ P method.F (method 0 : E) (method.beta i) (method.dualIterate i) -
    correctionPrefix i
  have hzero : Φ 0 = 0 := by
    dsimp only [Φ]
    rw [method.uβ_value_at_iterate]
    simp [correctionPrefix, method.dualIterate_zero]
  rw [show _ - correctionPrefix (k + 1) = Φ (k + 1) from rfl, ← sub_zero (Φ (k + 1)),
    ← hzero, ← Finset.sum_range_sub Φ, method.accumulatedOmegaStarError_def]
  refine Finset.sum_le_sum fun i _ => ?_
  exact sub_le_iff_le_add'.mpr
    (method.regularized_value_increment_le_omegaStar_step ν hH hω hβ_mono i)

/-- The initial supporting vector and the radius at the center control
the entire correction prefix, by concavity of the objective. -/
private theorem correction_upper
    (ν : NNReal) [hB : IsSelfConcordantBarrierOnWith P ν method.F]
    (hν : 1 ≤ (ν : ℝ)) (h0 : (hessian method.F (method 0 : E)).det ≠ 0)
    (k : ℕ) :
    let S := barrierSubgradientWeightSum (fun i ↦ (method.stepSize i : ℝ)) k
    let δ := HessianDualLocalNorm.ofDetNeZero method.F (method 0 : E)
      (method.iterate_hessian_isPositive 0) h0 (method.dualSubgradient (method 0))
    ∑ i ∈ Finset.range (k + 1), (method.stepSize i : ℝ) *
        method.dualSubgradient (method i) ((method i : E) - (method 0 : E)) ≤
      S * (δ * (3 * (ν : ℝ))) := by
  intro S δ
  have hctr := method.initial_min
  have hs := hB.subset_dikinEllipsoid_barrierParameter_add_two_sqrt_of_isMinOn
    (method 0) hctr
  dsimp only [S, barrierSubgradientWeightSum]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (method.stepSize i).2.le
  let d := (method i : E) - (method 0 : E)
  have hc := method.antitone_pairing i
  have hn : ‖d‖[method.F; (method 0 : E)] ≤ 3 * (ν : ℝ) := by
    have hm := hs (method i).2
    rw [mem_dikinEllipsoid_iff] at hm
    have ht : Real.sqrt (ν : ℝ) ≤ (ν : ℝ) := by
      exact Real.sqrt_le_iff.mpr ⟨ν.2, by nlinarith [mul_le_mul_of_nonneg_left hν ν.2]⟩
    dsimp only [d]
    linarith
  have hd : 0 ≤ δ := by dsimp [δ]; simp
  have hp : |inner ℝ (method.subgradient (method 0)) d| ≤
      δ * ‖d‖[method.F; (method 0 : E)] :=
    abs_inner_le_hessianDualLocalNorm_mul_hessianLocalNorm_of_detNeZero
      (method.iterate_hessian_isPositive 0) h0
  exact hc.trans ((le_abs_self _).trans (hp.trans (mul_le_mul_of_nonneg_left hn hd)))

/-- Theorem 7.3.1 assuming the numerical lower bound on the parameter.
The two summands inside the square root are as printed on page 544. -/
theorem maximalGap_upper_bound_of_one_le
    (ν : NNReal)
    [hB : IsSelfConcordantBarrierOnWith P ν method.F]
    (hν : 1 ≤ (ν : ℝ))
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (hβ_mono : ∀ i : ℕ, (method.beta i : ℝ) ≤ method.beta (i + 1))
    (k : ℕ) :
    let A := method.accumulatedOmegaStarError hH hω k
    let S := barrierSubgradientWeightSum (fun i ↦ (method.stepSize i : ℝ)) k
    let δ0 :=
      HessianDualLocalNorm.ofDetNeZero method.F (method 0 : E)
        (method.iterate_hessian_isPositive 0) (hH 0)
        (method.dualSubgradient (method 0))
    method.maximalGap k ≤
      A +
        (method.beta (k + 1) : ℝ) * (ν : ℝ) *
          (1 +
            2 * Real.log
              (1 +
                Real.sqrt (A / ((method.beta (k + 1) : ℝ) * (ν : ℝ)) +
                3 * ((S / (method.beta (k + 1) : ℝ)) * δ0)))) := by
  intro A S δ0
  let b := (method.beta (k + 1) : ℝ)
  let s := method.dualIterate (k + 1)
  let x₀ := (method 0 : E)
  let C := ∑ i ∈ Finset.range (k + 1), (method.stepSize i : ℝ) *
    method.dualSubgradient (method i) ((method i : E) - x₀)
  have hb : 0 < b := (method.beta (k + 1)).2
  have hn : 0 < (ν : ℝ) := zero_lt_one.trans_le hν
  have hC : C ≤ S * (δ0 * (3 * (ν : ℝ))) := method.correction_upper ν hν (hH 0) k
  have hmain : Uβ P method.F x₀ (method.beta (k + 1)) s - C ≤ A :=
    method.regularized_value_minus_correction_le_accumulated_omegaStar ν hH hω hβ_mono k
  have hbase : A - (-C) ≤ b * (ν : ℝ) *
      (A / (b * (ν : ℝ)) + 3 * (S / b * δ0)) := by
    rw [sub_neg_eq_add, mul_add, mul_div_cancel₀ A (mul_pos hb hn).ne']
    apply add_le_add le_rfl
    refine hC.trans_eq ?_
    field_simp
  apply method.maximalGap_le_of_gapFunction_bound
  intro y
  rw [method.aggregated_affine_gap_decomposition k y]
  apply Real.le_of_affine_log_barrier_bound (mul_pos hb hn) hbase
  intro α hα
  let z := x₀ + α • ((y : E) - x₀)
  have hz : z ∈ P := by
    rw [show z = (1 - α) • x₀ + α • (y : E) by dsimp [z]; module]
    exact hB.toIsStandardSelfConcordantOn.convexOn.1 (method 0).2 y.2 (sub_nonneg.mpr hα.2.le) hα.1
      (sub_add_cancel 1 α)
  have hlog : method.F z ≤ method.F x₀ - (ν : ℝ) * Real.log (1 - α) :=
    hB.segment_upper_bound_log_one_sub (method 0).2 y.2 hα
  have hu : s (z - x₀) - b * (method.F z - method.F x₀) ≤
      Uβ P method.F x₀ (method.beta (k + 1)) s := by
    rw [supportFunctionApproximation_value_eq_of_memArgmax _ _ _ _
      (method.active (k + 1))]
    have h := ((argmaxBeta_iff_score P method.F _).mp (method.active (k + 1))).2 z hz
    rw [map_sub, map_sub]
    dsimp only [b, s]
    linarith only [h]
  rw [show z - x₀ = α • ((y : E) - x₀) by dsimp [z]; abel, map_smul, smul_eq_mul] at hu
  change (1 - α) * -C + α * (s ((y : E) - x₀) - C) ≤
    A - b * (ν : ℝ) * Real.log (1 - α)
  linarith only [hu, hmain, mul_le_mul_of_nonneg_left hlog hb.le]


end BarrierSubgradientRun

namespace DualBarrierSubgradientMethod

variable {P : Set E} {f : E → ℝ} (method : DualBarrierSubgradientMethod P f)

/-- Forget unused oracle calls, retaining the actual run of Algorithm 7.12. -/
abbrev toBarrierRun : BarrierSubgradientRun P where
  F := method.F
  iterate := method.iterate
  subgradient := method.subgradient
  stepSize := method.stepSize
  beta := method.beta
  dualIterate := method.dualIterate
  dualIterate_zero := method.dualIterate_zero
  update := method.dualIterate_succ_eq
  active i := method.uStar_argmax (method.beta i) (method.dualIterate i)
  antitone_pairing i := by
    have ha := (isConcaveSubgradientAt_iff _ _ _).mp
      (method.subgradient_spec (method 0)) (method i : E)
    have hb := (isConcaveSubgradientAt_iff _ _ _).mp
      (method.subgradient_spec (method i)) (method 0 : E)
    rw [← neg_sub (method i : E) (method 0 : E), inner_neg_right] at hb
    linarith only [ha, hb]

/-- The barrier owner supplies Hessian positivity at every iterate of the method. -/
theorem iterate_hessian_isPositive
    [IsStandardSelfConcordantOn P method.F] (i : ℕ) :
    (hessian method.F (method i : E)).IsPositive :=
  (inferInstance : IsStandardSelfConcordantOn P method.F).hessian_isPositive (method i).2

/-- The accumulated barrier error term
`A_k = ∑_{i=0}^k β_i ω_* ((λ_i / β_i) ‖g_i‖*_(x_i))` for the actual Chapter 7 method data, where
`g_i` is the chosen subgradient at the iterate `x_i = method i`. The hypothesis `hω` records the
domain condition needed to evaluate `ω_*` at each stage. -/
def accumulatedOmegaStarError
    [IsStandardSelfConcordantOn P method.F]
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) fun i ↦
    let δi :=
      HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
        (method.iterate_hessian_isPositive i) (hH i)
        (method.dualSubgradient (method i))
    let τi : Set.Iio (1 : ℝ) := ⟨
      (method.stepSize i : ℝ) * δi / method.beta i,
      by
        have hlt : (method.stepSize i : ℝ) * δi < (method.beta i : ℝ) := by
          simpa [δi] using hω i
        exact (div_lt_iff₀ (method.beta i).2).2 (by simpa using hlt)⟩
    (method.beta i : ℝ) * selfConcordantOmegaStar τi

/-- Evaluating `method.accumulatedOmegaStarError hH hω k` gives the finite sum
`∑_{i=0}^k β_i ω_* ((λ_i / β_i) ‖g_i‖*_(x_i))` attached to the actual method data. -/
theorem accumulatedOmegaStarError_def
    [IsStandardSelfConcordantOn P method.F]
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (k : ℕ) :
    method.accumulatedOmegaStarError hH hω k =
      Finset.sum (Finset.range (k + 1)) fun i ↦
        let δi :=
          HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
            (method.iterate_hessian_isPositive i) (hH i)
            (method.dualSubgradient (method i))
        let τi : Set.Iio (1 : ℝ) := ⟨
          (method.stepSize i : ℝ) * δi / method.beta i,
          by
            exact
              (div_lt_iff₀ (method.beta i).2).2 (by
                simpa [δi] using hω i)⟩
        (method.beta i : ℝ) * selfConcordantOmegaStar τi :=
  rfl


/-- Theorem 7.3.1 assuming the numerical lower bound on the parameter.
The two summands inside the square root are as printed on page 544. -/
theorem maximalGap_upper_bound_of_one_le
    (ν : NNReal)
    [hB : IsSelfConcordantBarrierOnWith P ν method.F]
    (hν : 1 ≤ (ν : ℝ))
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (hβ_mono : ∀ i : ℕ, (method.beta i : ℝ) ≤ method.beta (i + 1))
    (k : ℕ) :
    let A := method.accumulatedOmegaStarError hH hω k
    let S := barrierSubgradientWeightSum (fun i ↦ (method.stepSize i : ℝ)) k
    let δ0 :=
      HessianDualLocalNorm.ofDetNeZero method.F (method 0 : E)
        (method.iterate_hessian_isPositive 0) (hH 0)
        (method.dualSubgradient (method 0))
    method.maximalGap k ≤
      A +
        (method.beta (k + 1) : ℝ) * (ν : ℝ) *
          (1 +
            2 * Real.log
              (1 +
                Real.sqrt (A / ((method.beta (k + 1) : ℝ) * (ν : ℝ)) +
                3 * ((S / (method.beta (k + 1) : ℝ)) * δ0)))) := by
  exact method.toBarrierRun.maximalGap_upper_bound_of_one_le ν hν hH hω hβ_mono k

/-- Theorem 7.14, the maximal-gap bound (7.3.16) of Theorem 7.3.1. -/
theorem maximalGap_upper_bound
    (ν : NNReal)
    [IsSelfConcordantBarrierOnWith P ν method.F]
    (hboundary : HasBarrierBoundaryGrowthOn P method.F)
    (hfront : (frontier P).Nonempty)
    (hH : ∀ i : ℕ, (hessian method.F (method i : E)).det ≠ 0)
    (hω :
      ∀ i : ℕ,
        (method.stepSize i : ℝ) *
            HessianDualLocalNorm.ofDetNeZero method.F (method i : E)
              (method.iterate_hessian_isPositive i) (hH i)
              (method.dualSubgradient (method i)) <
          method.beta i)
    (hβ_mono : ∀ i : ℕ, (method.beta i : ℝ) ≤ method.beta (i + 1))
    (k : ℕ) :
    let A := method.accumulatedOmegaStarError hH hω k
    let S := barrierSubgradientWeightSum (fun i ↦ (method.stepSize i : ℝ)) k
    let δ0 :=
      HessianDualLocalNorm.ofDetNeZero method.F (method 0 : E)
        (method.iterate_hessian_isPositive 0) (hH 0)
        (method.dualSubgradient (method 0))
    method.maximalGap k ≤
      A +
        (method.beta (k + 1) : ℝ) * (ν : ℝ) *
          (1 +
            2 * Real.log
              (1 +
                Real.sqrt (A / ((method.beta (k + 1) : ℝ) * (ν : ℝ)) +
                3 * ((S / (method.beta (k + 1) : ℝ)) * δ0)))) := by
  have hn : 1 ≤ ν :=
    IsSelfConcordantBarrierOnWith.one_le_parameter_of_nonempty_boundaryGrowth
      ⟨_, (method 0).2⟩ hfront (inferInstance : IsSelfConcordantBarrierOnWith P ν method.F)
      hboundary
  exact method.maximalGap_upper_bound_of_one_le ν (by exact_mod_cast hn) hH hω hβ_mono k

end DualBarrierSubgradientMethod
