/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_7_2

/-! # A positive ratio below one quarter can already cross the outer ball

For the scalar cubic, start at four with initial multiplier -10 and radius
three. The accepted step of length three has ratio 63/1224. All subsequent
iterates halve. The objective stays in [0,64] along the entire trajectory.
The old interval implication cannot force a drop of 65. Both the old and
the revised multiplier conditions are checked separately below.
-/

noncomputable section
open Filter Matrix CompositeNonsmoothTrustRegion
open scoped SunYuanFirstOrder Matrix.Norms.L2Operator

namespace SunYuan.FirstExit

abbrev V := EuclideanSpace ℝ (Fin 1)
abbrev Mat := Matrix (Fin 1) (Fin 1) ℝ

def pt (a : ℝ) : V := !₂[a]
def M (b : ℝ) : Mat := !![b]

@[simp] lemma coord (a : ℝ) (i : Fin 1) : pt a i = a := by fin_cases i; rfl
@[simp] lemma matrix_entry (b : ℝ) (i j : Fin 1) : M b i j = b := by
  fin_cases i; fin_cases j; rfl

lemma norm1 (z : Fin 1 → ℝ) : l2Norm z = |z 0| := by
  rw [l2Norm_eq_sqrt_sum_sq]
  simp [Real.sqrt_sq_eq_abs]

lemma normV (z : V) : ‖z‖ = |z 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp

lemma pair (x y : V) : inner ℝ x y = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

def cube (x : V) := x 0 ^ 3

def F : CompositeNonsmoothOptimizationProblem 1 1 where
  smoothMap := fun x => cube x • pt 1
  outerFunction := fun y => y 0
  smoothMap_contDiff := by unfold cube; fun_prop
  outerFunction_convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    exact le_rfl

@[simp] lemma val (x : V) : F x = x 0 ^ 3 := by
  simp [F, cube]

lemma component (i : Fin 1) : (fun x : V => F.smoothMap x i) = cube := by
  ext x
  simp [F]

lemma dc (x : V) : HasFDerivAt (fun v : V => v 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

lemma deriv (x : V) : HasFDerivAt cube
    ((3 * x 0 ^ 2) • (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)) x := by
  simpa using! (dc x).pow 3

lemma grad (x : V) : gradient cube x = (3 * x 0 ^ 2) • pt 1 := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : InnerProductSpace.toDual ℝ V ((3 * x 0 ^ 2) • pt 1) =
      (3 * x 0 ^ 2) • (EuclideanSpace.proj 0 : V →L[ℝ] ℝ) := by
    ext z
    simp [InnerProductSpace.toDual_apply_apply, pair]
  rw [he]
  exact deriv x

lemma hessian (x : V) : hessianMatrixAt cube x = M (6 * x 0) := by
  have h : HasFDerivAt (gradient cube)
      (Matrix.toEuclideanLin (M (6 * x 0))).toContinuousLinearMap x := by
    rw [show gradient cube = fun v : V => (3 * v 0 ^ 2) • pt 1 from funext grad]
    convert! (((dc x).pow 2).const_mul (3:ℝ)).smul_const
      (pt 1) using 1
    ext v i
    fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    ring
  rw [hessianMatrixAt, hessianAt, h.fderiv]
  exact (Matrix.toEuclideanCLM : Mat ≃⋆ₐ[ℝ] V →L[ℝ] V).symm_apply_apply _

lemma jac (x : V) : compositeNonsmoothJacobianTranspose F.smoothMap x = M (3 * x 0 ^ 2) := by
  have hg : fderiv ℝ F.smoothMap x =
      (Matrix.toEuclideanLin (M (3 * x 0 ^ 2))).toContinuousLinearMap := by
    rw [show F.smoothMap = fun y => cube y • pt 1 from rfl, ((deriv x).smul_const _).fderiv]
    ext d i
    fin_cases i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [compositeNonsmoothJacobianTranspose_eq, hg]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

lemma subgrad (y : V) : Chapter14.IsSubgradientAt F.outerFunction y (pt 1) := by
  rw [Chapter14.isSubgradientAt_iff]
  intro v
  rw [pair]
  simp [F]

lemma unique_subgrad {y z : V} (h : Chapter14.IsSubgradientAt F.outerFunction y z) :
    z = pt 1 := by
  rw [Chapter14.isSubgradientAt_iff] at h
  have hl := h (y - pt 1)
  have hu := h (y + pt 1)
  simp [pair, F] at hl hu
  ext i
  fin_cases i
  rw [coord]
  change z 0 = 1
  linarith

lemma directional (x d : V) :
    inner ℝ d (WithLp.toLp 2
      ((compositeNonsmoothJacobianTranspose F.smoothMap x).mulVec (pt 1).ofLp)) =
        DF[F](x, d) := by
  let v := inner ℝ d (WithLp.toLp 2
    ((compositeNonsmoothJacobianTranspose F.smoothMap x).mulVec (pt 1).ofLp))
  have he : compositeNonsmoothDirectionalValueSet F.outerFunction F.smoothMap x d = {v} := by
    ext a
    constructor
    · rintro ⟨lam, h, rfl⟩
      rw [unique_subgrad (y := F.smoothMap x) (z := lam) h]
      rfl
    · rintro (rfl : a = v)
      exact ⟨pt 1, subgrad _, rfl⟩
  rw [CompositeNonsmoothOptimizationProblem.firstOrderModel, compositeNonsmoothDF, he,
    csSup_singleton]

def a : ℕ → ℝ
  | 0 => 4
  | 1 => 4
  | k+2 => (1/2 : ℝ)^k

def X (k : ℕ) := pt (a k)
def d (k : ℕ) := if k = 1 then pt (-3) else pt (-a k/2)
def w (k : ℕ) := if k = 0 then pt (-10) else pt 1
def R (k : ℕ) : ℝ := if k = 1 then 3 else 3/4

lemma pos (k : ℕ) : 0 < a k := by
  match k with
  | 0 | 1 => norm_num [a]
  | k+2 => rw [a]; positivity

lemma small {k : ℕ} (hk : 2 ≤ k) : a k ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm, a]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma half {k : ℕ} (hk : 2 ≤ k) : a (k+1) = a k / 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 2 j, Nat.add_right_comm, a, a, pow_succ]
  ring

lemma update {k : ℕ} (hk : 1 ≤ k) :
    X (k+1) = trialPoint X d k := by
  ext i
  by_cases h : k = 1
  · subst k
    norm_num [X, trialPoint, d, a]
  simp [trialPoint, X, d, h, half (k := k) (by omega)]
  ring

lemma direction {k : ℕ} (hk : 1 ≤ k) :
    0 < l2Norm (d k).ofLp ∧ l2Norm (d k).ofLp ≤ R k := by
  rw [norm1]
  by_cases h : k = 1
  · norm_num [d, h, R]
  simp only [d, R, if_neg h, coord, abs_of_neg (by linarith [pos k] : -a k/2 < 0)]
  constructor <;> linarith [pos k, small (k := k) (by omega)]

lemma curvature (k : ℕ) :
    hessianApproximationAt F X w k = M (w (k-1) 0 * (6 * a k)) := by
  change (∑ i : Fin 1, w (k-1) i • hessianMatrixAt
    (fun z : V => F.smoothMap z i) (X k)) = _
  simp only [Fin.sum_univ_one, component, hessian]
  ext i j
  simp [X]

lemma model (k : ℕ) (v : V) :
    modelAt F X w k v =
      a k ^ 3 + 3 * a k ^ 2 * v 0 + 3 * w (k-1) 0 * a k * (v 0)^2 := by
  rw [modelAt, compositeNonsmoothTrustRegionModel, curvature, jac]
  change ((F.smoothMap (X k) + _) : V) 0 + _ = _
  simp [X, F, cube, Matrix.mulVec, dotProduct]
  ring

lemma solve {k : ℕ} (hk : 1 ≤ k) :
    IsCompositeNonsmoothTrustRegionSolution l2Norm F (X k)
      (hessianApproximationAt F X w k) (R k) (d k) := by
  rw [isCompositeNonsmoothTrustRegionSolution_iff]
  refine ⟨(direction hk).2, ?_⟩
  intro v hv
  change modelAt F X w k (d k) ≤ modelAt F X w k v
  rw [model, model]
  by_cases h : k = 1
  · subst k
    rw [norm1] at hv
    change |v 0| ≤ 3 at hv
    obtain ⟨hl, hu⟩ := abs_le.mp hv
    norm_num [d, w, a]
    nlinarith
  have hm : k - 1 ≠ 0 := by omega
  simp only [d, w, if_neg h, if_neg hm, coord]
  nlinarith only [mul_nonneg (pos k).le (sq_nonneg (v 0 + a k/2))]

lemma pred {k : ℕ} (hk : 1 ≤ k) :
    modelAt F X w k 0 - modelAt F X w k (d k) =
      if k = 1 then 1224 else 3 / 4 * a k ^ 3 := by
  rw [model, model]
  by_cases h : k = 1
  · subst k
    norm_num [a, d, w]
  have hm : k - 1 ≠ 0 := by omega
  simp [d, w, h, hm]
  ring

lemma ratio {k : ℕ} (hk : 1 ≤ k) :
    reductionRatioAt F X w d k = if k = 1 then 63/1224 else 7/6 := by
  rw [reductionRatioAt, ← update hk, pred hk, val, val, X, X, coord, coord]
  by_cases h : k = 1
  · subst k; norm_num [a]
  rw [if_neg h, if_neg h, half (by omega)]
  have ht := pos k
  field_simp
  ring

lemma good {k : ℕ} (hk : 1 ≤ k) : 0 < reductionRatioAt F X w d k := by
  rw [ratio hk]
  split <;> norm_num

lemma radius {k : ℕ} (hk : 1 ≤ k) :
    R (k+1) = if reductionRatioAt F X w d k < (1/4:ℝ) then l2Norm (d k).ofLp / 4
      else if 3/4 < reductionRatioAt F X w d k ∧ l2Norm (d k).ofLp = R k then
        2 * R k else R k := by
  rw [ratio hk, norm1]
  by_cases h : k = 1
  · subst k; norm_num [d, R]
  have hs := small (k := k) (by omega)
  have hne : |(d k) 0| ≠ R k := by
    simp only [d, R, if_neg h, coord, abs_of_neg (by linarith [pos k] : -a k/2 < 0)]
    linarith
  rw [if_neg h, if_neg (by norm_num), if_neg (fun he => hne he.2)]
  simp [R, h, show k ≠ 0 by omega]

lemma dual (k : ℕ) (hk : 1 ≤ k) :
    IsCompositeNonsmoothAcceptedStepMultiplier F (X k) (d k)
      (hessianApproximationAt F X w k) l2Norm (R k) (w k) := by
  have hw : w k = pt 1 := if_neg (by omega)
  rw [hw]
  refine ⟨subgrad _, (if k = 1 then 768 else 0), by split <;> norm_num,
    (fun _ => -1), ?_, ?_, ?_⟩
  · intro z
    rw [norm1, norm1]
    have hd : d k 0 < 0 := by
      unfold d
      split <;> rw [coord] <;> linarith [pos k]
    rw [abs_of_neg hd]
    simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply]
    linarith [neg_le_abs (z 0)]
  · intro i
    rw [jac, curvature]
    by_cases h : k = 1
    · subst k
      norm_num [X, d, w, a, Matrix.mulVec, dotProduct]
    have hm : k-1 ≠ 0 := by omega
    simp [X, d, w, h, hm, Matrix.mulVec, dotProduct]
    ring
  · rw [norm1]
    by_cases h : k = 1
    · subst k; norm_num [R, d]
    simp [h]

def run : CompositeNonsmoothTrustRegionMethod 1 1 l2Norm where
  problem := F
  componentContDiff i := by rw [component]; unfold cube; fun_prop
  initialPoint := X 1
  initialMultiplier := w 0
  initialRadius := 3
  epsilon := 0
  iterate := X
  multiplier := w
  direction := d
  trustRegionRadius := R
  initialRadius_pos := by norm_num
  epsilon_nonneg := le_rfl
  iterate_one := rfl
  multiplier_zero := rfl
  trustRegionRadius_one := rfl
  direction_subproblem_solution _ hk := solve hk
  predictedReduction_pos k hk _ := by
    rw [trustRegionPredictedReduction, pred hk]
    have := pos k
    split <;> positivity
  trustRegionRadius_succ _ hk _ := radius hk
  iterate_succ_of_positive_ratio _ hk _ _ := update hk
  multiplier_of_positive_ratio k hk _ _ := dual k hk
  iterate_succ_of_nonpositive_ratio _ hk _ hr := ((good hk).not_ge hr).elim
  multiplier_of_nonpositive_ratio _ hk _ hr := ((good hk).not_ge hr).elim

section

variable {n m : ℕ}

/-- The old accepted-step field used a subgradient at the trial point
and a directional-derivative identity. -/
def OldMultiplier
    (problem : CompositeNonsmoothOptimizationProblem n m) (x d : Chapter14.Point n) (lam : (Chapter14.Point m)) : Prop :=
  Chapter14.IsSubgradientAt problem.outerFunction (problem.smoothMap x) lam ∧
    inner ℝ d
      (WithLp.toLp 2
        ((compositeNonsmoothJacobianTranspose problem.smoothMap x).mulVec lam.ofLp)) =
      DF[problem](x, d)

/-- The original algorithm interface, with the former multiplier rule. -/
structure OldRun
    (n m : ℕ) (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] where
  problem : CompositeNonsmoothOptimizationProblem n m
  componentContDiff :
    ∀ i : Fin m, ContDiff ℝ 2 (fun y : Chapter14.Point n ↦ problem.smoothMap y i)
  initialPoint : Chapter14.Point n
  initialMultiplier : Chapter14.Point m
  initialRadius : ℝ
  epsilon : ℝ
  iterate : ℕ → Chapter14.Point n
  multiplier : ℕ → Chapter14.Point m
  direction : ℕ → Chapter14.Point n
  trustRegionRadius : ℕ → ℝ
  initialRadius_pos : 0 < initialRadius
  epsilon_nonneg : 0 ≤ epsilon
  iterate_one : iterate 1 = initialPoint
  multiplier_zero : multiplier 0 = initialMultiplier
  trustRegionRadius_one : trustRegionRadius 1 = initialRadius
  direction_subproblem_solution
      (k : ℕ) (_hk : 1 ≤ k) :
      IsCompositeNonsmoothTrustRegionSolution
        ρ
        problem
        (iterate k)
        (CompositeNonsmoothTrustRegion.hessianApproximationAt problem iterate multiplier k)
        (trustRegionRadius k)
        (direction k)
  predictedReduction_pos
      (k : ℕ) (_hk : 1 ≤ k) (_hContinue : epsilon < ρ (direction k).ofLp) :
      0 <
        trustRegionPredictedReduction
          (CompositeNonsmoothTrustRegion.modelAt problem iterate multiplier k)
          (direction k)
  trustRegionRadius_succ
      (k : ℕ) (_hk : 1 ≤ k) (_hContinue : epsilon < ρ (direction k).ofLp) :
      trustRegionRadius (k + 1) =
        if CompositeNonsmoothTrustRegion.reductionRatioAt
              problem
              iterate
              multiplier
              direction
              k <
            (1 / 4 : ℝ) then
          ρ (direction k).ofLp / 4
        else if (3 / 4 : ℝ) <
              CompositeNonsmoothTrustRegion.reductionRatioAt
                problem
                iterate
                multiplier
                direction
                k ∧
              ρ (direction k).ofLp = trustRegionRadius k then
          2 * trustRegionRadius k
        else
          trustRegionRadius k
  iterate_succ_of_positive_ratio
      (k : ℕ) (_hk : 1 ≤ k) (_hContinue : epsilon < ρ (direction k).ofLp)
      (_hrk :
        0 <
          CompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            multiplier
            direction
            k) :
      iterate (k + 1) = CompositeNonsmoothTrustRegion.trialPoint iterate direction k
  multiplier_of_positive_ratio
      (k : ℕ) (_hk : 1 ≤ k) (_hContinue : epsilon < ρ (direction k).ofLp)
      (_hrk :
        0 <
          CompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            multiplier
            direction
            k) :
      OldMultiplier
        problem
        (CompositeNonsmoothTrustRegion.trialPoint iterate direction k)
        (direction k)
        (multiplier k)
  iterate_succ_of_nonpositive_ratio
      (k : ℕ) (_hk : 1 ≤ k) (_hContinue : epsilon < ρ (direction k).ofLp)
      (_hrk :
        CompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            multiplier
            direction
            k ≤
          0) :
      iterate (k + 1) = iterate k
  multiplier_of_nonpositive_ratio
      (k : ℕ) (_hk : 1 ≤ k) (_hContinue : epsilon < ρ (direction k).ofLp)
      (_hrk :
        CompositeNonsmoothTrustRegion.reductionRatioAt
            problem
            iterate
            multiplier
            direction
            k ≤
          0) :
      multiplier k = multiplier (k - 1)

namespace OldRun

variable {ρ : (Fin n → ℝ) → ℝ} [IsVectorNorm ρ]

def reductionRatioAt
    (method : OldRun n m ρ) (k : ℕ) : ℝ :=
  CompositeNonsmoothTrustRegion.reductionRatioAt
    method.problem
    method.iterate
    method.multiplier
    method.direction
    k

def stopsAt (method : OldRun n m ρ) (k : ℕ) : Prop :=
  ρ (method.direction k).ofLp ≤ method.epsilon

end OldRun

def original : OldRun 1 1 l2Norm where
  problem := run.problem
  componentContDiff := run.componentContDiff
  initialPoint := run.initialPoint
  initialMultiplier := run.initialMultiplier
  initialRadius := run.initialRadius
  epsilon := run.epsilon
  iterate := run.iterate
  multiplier := run.multiplier
  direction := run.direction
  trustRegionRadius := run.trustRegionRadius
  initialRadius_pos := run.initialRadius_pos
  epsilon_nonneg := run.epsilon_nonneg
  iterate_one := run.iterate_one
  multiplier_zero := run.multiplier_zero
  trustRegionRadius_one := run.trustRegionRadius_one
  direction_subproblem_solution := run.direction_subproblem_solution
  predictedReduction_pos := run.predictedReduction_pos
  trustRegionRadius_succ := run.trustRegionRadius_succ
  iterate_succ_of_positive_ratio := run.iterate_succ_of_positive_ratio
  multiplier_of_positive_ratio k hk _ _ := by
    have he : run.multiplier k = pt 1 := show w k = pt 1 from if_neg (by omega)
    rw [he]
    exact ⟨subgrad _, directional _ _⟩
  iterate_succ_of_nonpositive_ratio := run.iterate_succ_of_nonpositive_ratio
  multiplier_of_nonpositive_ratio := run.multiplier_of_nonpositive_ratio

/-- The original interval estimate, specialized to scalar problems. -/
def Claim : Prop :=
  ∀ (method : OldRun 1 1 l2Norm)
    (_h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {xStar : Chapter14.Point 1} {φ : ℕ → ℕ} {c rOut η δw : ℝ}
    (DirectWitness : ℕ → Prop)
    {j e : ℕ}
    (_hη_nonneg : 0 ≤ η)
    (_hc_le_buffered : c ≤ η * rOut / 64)
    (_hφj_pos : 1 ≤ φ j)
    (_hjIn : method.iterate (φ j) ∈ Metric.closedBall xStar (rOut / 2))
    (_hδw_le_buffered : δw ≤ rOut / 16)
    (_hEntryLarge : δw < method.trustRegionRadius (φ j))
    (_he_gt : e > φ j)
    (_heOut : method.iterate e ∉ Metric.closedBall xStar rOut)
    (_hOuter :
      ∀ i : ℕ,
        φ j ≤ i →
        i < e →
          method.iterate i ∈ Metric.closedBall xStar rOut)
    (_hLargeRatioDirect :
      ∀ {k : ℕ}, 1 ≤ k →
        method.iterate k ∈ Metric.closedBall xStar rOut →
        δw / 4 ≤ method.trustRegionRadius k →
        (1 / 4 : ℝ) ≤ method.reductionRatioAt k →
          DirectWitness k)
    (_hNoDirectWitness_smallEntry_forces_smallTail :
      ∀ {t e : ℕ}, 1 ≤ t → t < e →
        (∀ i ∈ Finset.Icc t (e - 1),
          method.iterate i ∈ Metric.closedBall xStar rOut) →
        method.trustRegionRadius t ≤ δw →
        (∀ i ∈ Finset.Icc t (e - 1), ¬ DirectWitness i) →
        ∀ i ∈ Finset.Icc t (e - 1), method.trustRegionRadius i ≤ δw)
    (_hStepDrop :
      ∀ {i : ℕ}, 1 ≤ i →
        method.iterate i ∈ Metric.closedBall xStar rOut →
        method.trustRegionRadius i ≤ δw →
        (η / 16) * ‖method.iterate (i + 1) - method.iterate i‖ ≤
          method.problem (method.iterate i) -
            method.problem (method.iterate (i + 1)))
    (_hNoDirect :
      ¬ ∃ i ∈ Finset.Icc (φ j) (e - 1), DirectWitness i),
    ∃ k l : ℕ,
      φ j ≤ k ∧
        k < l ∧
          c ≤
            method.problem (method.iterate k) -
              method.problem (method.iterate l)

lemma large (i : ℕ) : (1:ℝ)/16 < original.trustRegionRadius i := by
  change (1:ℝ)/16 < R i
  unfold R
  split <;> norm_num

lemma bounded {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ original.problem (original.iterate k) ∧ original.problem (original.iterate k) ≤ 64 := by
  change 0 ≤ F (X k) ∧ F (X k) ≤ 64
  rw [val, X, coord]
  have h := pos k
  refine ⟨by positivity, ?_⟩
  by_cases he : k = 1
  · norm_num [he, a]
  have ha : a k ≤ 4 := (small (k := k) (by omega)).trans (by norm_num)
  exact (pow_le_pow_left₀ h.le ha 3).trans (by norm_num)

theorem not_witnessFreeLargeEntryFirstExit_intervalDrop : ¬ Claim := by
  intro h
  have hn : ∀ k, 1 ≤ k → ¬original.stopsAt k :=
    fun _ hk => (direction hk).1.not_ge
  have hout : original.iterate 2 ∉ Metric.closedBall (X 1) 2 := by
    change X 2 ∉ Metric.closedBall (X 1) 2
    rw [Metric.mem_closedBall, dist_eq_norm, normV]
    norm_num [X, a]
  have hratio : original.reductionRatioAt 1 < 1/4 := by
    change reductionRatioAt F X w d 1 < 1/4
    rw [ratio le_rfl]
    norm_num
  obtain ⟨k, l, hk, hkl, hdrop⟩ := h original hn
    (xStar := X 1) (φ := fun _ => 1) (c := 65) (rOut := 2) (η := 4096) (δw := 1/16)
    (fun k => k ≠ 1) (j := 0) (e := 2) (by norm_num) (by norm_num) le_rfl
    (show X 1 ∈ Metric.closedBall (X 1) (2/2) by simp)
    (by norm_num) (large 1) (by decide) hout (by
      intro i hi hi'
      obtain rfl : i = 1 := by omega
      change X 1 ∈ Metric.closedBall (X 1) 2
      simp) (by
      intro i _ _ _ hl he
      subst i
      exact hratio.not_ge hl)
    (fun {_ _} _ _ _ hsmall => ((large _).not_ge hsmall).elim)
    (fun {_} _ _ hsmall => ((large _).not_ge hsmall).elim)
    (by
      rintro ⟨i, hi, hn'⟩
      rw [Finset.mem_Icc] at hi
      exact hn' (by omega))
  linarith only [hdrop, (bounded hk).2, (bounded (hk.trans hkl.le)).1]

end
end SunYuan.FirstExit
