/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Example_5_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Remark_12_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Proposition_14_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Remark_14_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Theorem_18_15

open scoped BigOperators Gradient InnerProductSpace

noncomputable section

universe u v

namespace ERealFunction

section StrongerDifferentiabilityNotions

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I : Type v} [Fintype I]
variable (f : I → H → Set.Ioi (⊥ : EReal)) (hf : ∀ i, f i ∈ Γ₀(H)) (α : I → ℝ)

/-- The real-valued potential `∑ i, α i (f_i^* □ q)` from Moreau's formula, written using the
unit Moreau envelopes of the Fenchel conjugates `f_i^*`. -/
abbrev weightedConjugateMoreauAverage (x : H) : ℝ :=
  ∑ i, α i * (({}^[(1 : PosReal)] ((f i)∗[hf i])) x).toReal

/-- The shifted conjugate
`(∑ i, α i (f_i^* □ q))^* - q`, encoded through the unit-parameter case of
`conjugateSubInvHalfSquaredNorm` from Proposition 14.2. -/
abbrev weightedMoreauAverageShiftedConjugate : H → Set.Ioi (⊥ : EReal) :=
  conjugateSubInvHalfSquaredNorm (weightedConjugateMoreauAverage f hf α) (1 : PosReal)

/-- The real-valued potential `∑ i, α i (f_i □ q)` from Moreau's decomposition, written using the
unit Moreau envelopes of the original functions `f_i`. -/
abbrev weightedPrimalMoreauAverage (x : H) : ℝ :=
  ∑ i, α i * (({}^[(1 : PosReal)] (f i)) x).toReal

/-- Helper for Corollary 18.20: unit Moreau envelopes of `Γ₀(H)` members are finite-valued. -/
lemma unit_moreau_ne_top_ne_bot
    {g : H → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(H)) (x : H) :
    ({}^[(1 : PosReal)] g) x ≠ ⊤ ∧ ({}^[(1 : PosReal)] g) x ≠ ⊥ :=
  moreauEnvelope_ne_top_ne_bot_of_mem_gammaZero_local g hg 1 x

/-- Helper for Corollary 18.20: the unit Moreau envelope of a member of `Γ₀(H)` is convex. -/
private theorem convexOn_toReal_unit_moreauEnvelope
    {g : H → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(H)) :
    _root_.ConvexOn ℝ Set.univ (fun x : H ↦ (({}^[(1 : PosReal)] g) x).toReal) := by
  -- The envelope is attained at the proximal point, where `g` is finite.
  have hvalue : ∀ x : H, ∃ p ∈ effectiveDomain g,
      (({}^[(1 : PosReal)] g) x).toReal = (g p : EReal).toReal + 1 / 2 * ‖x - p‖ ^ 2 := by
    intro x
    have hx := moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero g hg 1 x
    generalize Prox[(1 : PosReal), g, hg] x = p at hx
    have hp : (g p : EReal) ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hx
      exact (unit_moreau_ne_top_ne_bot hg x).1 hx
    refine ⟨p, mem_effectiveDomain_iff.2 (lt_top_iff_ne_top.2 hp), ?_⟩
    rw [hx, EReal.toReal_add hp (g p).2.ne' (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
    change _ + ‖x - p‖ ^ 2 / (2 * 1) = _
    ring
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := hvalue x
  obtain ⟨r, hr, hyr⟩ := hvalue y
  have hmem : a • p + b • r ∈ effectiveDomain g := hg.2.convex_effectiveDomain hp hr ha hb hab
  have hjensen := hg.2.toReal_convexOn_effectiveDomain.2 hp hr ha hb hab
  -- Test the infimum at the convex combination of the two proximal points.
  have hle : (({}^[(1 : PosReal)] g) (a • x + b • y)).toReal ≤
      (g (a • p + b • r) : EReal).toReal +
        1 / 2 * ‖a • x + b • y - (a • p + b • r)‖ ^ 2 := by
    have h : ({}^[(1 : PosReal)] g) (a • x + b • y) ≤ (g (a • p + b • r) : EReal) +
        (((1 / (2 * ((1 : PosReal) : ℝ))) * ‖a • x + b • y - (a • p + b • r)‖ ^ 2 : ℝ) :
          EReal) := by
      rw [moreauEnvelope_apply]
      exact iInf_le _ (a • p + b • r)
    rw [← EReal.coe_toReal (unit_moreau_ne_top_ne_bot hg _).1 (unit_moreau_ne_top_ne_bot hg _).2,
      ← EReal.coe_toReal (mem_effectiveDomain_iff.1 hmem).ne (g _).2.ne', ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
    refine h.trans_eq ?_
    change _ + 1 / (2 * 1) * _ = _
    ring
  have hnorm : ‖a • x + b • y - (a • p + b • r)‖ ^ 2 ≤ a * ‖x - p‖ ^ 2 + b * ‖y - r‖ ^ 2 := by
    have h := ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := H))).pow
      (fun _ _ ↦ norm_nonneg _) 2).2 (Set.mem_univ (x - p)) (Set.mem_univ (y - r)) ha hb hab
    have e : a • x + b • y - (a • p + b • r) = a • (x - p) + b • (y - r) := by
      rw [smul_sub, smul_sub]
      abel
    rw [e]
    simpa only [Pi.pow_apply, smul_eq_mul] using h
  have hjensen' : (g (a • p + b • r) : EReal).toReal ≤
      a * (g p : EReal).toReal + b * (g r : EReal).toReal := hjensen
  change (({}^[(1 : PosReal)] g) (a • x + b • y)).toReal ≤
    a * (({}^[(1 : PosReal)] g) x).toReal + b * (({}^[(1 : PosReal)] g) y).toReal
  rw [hxp, hyr]
  linarith

omit [CompleteSpace H] in
/-- Helper for Corollary 18.20: nonnegative weighted finite sums of convex functions are
convex. -/
private theorem convexOn_univ_weighted_sum {u : I → H → ℝ} {α : I → ℝ}
    (hu : ∀ i, _root_.ConvexOn ℝ Set.univ (u i)) (hα : ∀ i, 0 ≤ α i) :
    _root_.ConvexOn ℝ Set.univ (fun x : H ↦ ∑ i, α i * u i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left
    ((hu i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab) (hα i)
  simp only [smul_eq_mul] at h
  linarith

section
omit [Fintype I]

include hf in
/-- Helper for Corollary 18.20: each unit Moreau summand of `f_i ∈ Γ₀(H)` is convex. -/
lemma unit_moreau_convexOn (i : I) :
    _root_.ConvexOn ℝ Set.univ
      (fun x : H ↦ (({}^[(1 : PosReal)] (f i)) x).toReal) :=
  convexOn_toReal_unit_moreauEnvelope (hf i)

/-- Helper for Corollary 18.20: the unit Moreau decomposition is the `γ = 1` specialization of
Theorem 14.3, recorded in Remark 14.4. -/
lemma moreauEnvelope_add_unit_conjugateMoreauEnvelope_eq_halfSquaredNorm
    (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H)) :
    ({}^[(1 : PosReal)] g) + ({}^[(1 : PosReal)] (g∗[hg])) =
      (halfSquaredNorm : H → Set.Ioi (⊥ : EReal)).asEReal :=
  moreauEnvelope_add_conjugateMoreauEnvelope_eq_unitMoreauQuadraticKernel g hg

/-- Helper for Corollary 18.20: for `g ∈ Γ₀(H)`, the proximal operator of `g` is the gradient of
the unit Moreau envelope of `g^*`; this is Remark 14.4 (4). -/
lemma proximityOperator_eq_gradient_unit_conjugateMoreauEnvelope_of_mem_gammaZero
    {g : H → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(H)) :
    Prox[g, hg] =
      ∇ (fun y : H ↦ (({}^[(1 : PosReal)] (g∗[hg])) y).toReal) :=
  proximityOperator_eq_gradient_conjugateMoreauEnvelope_toReal_of_mem_gammaZero g hg

/-- Helper for Corollary 18.20: Moreau's unit decomposition rewrites
`q - (f_i^* □ q)` as `f_i □ q`. -/
lemma halfSquaredNorm_sub_unit_conjugateMoreau_eq_unit_moreau
    (i : I) (x : H) :
    ((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) -
        (({}^[(1 : PosReal)] ((f i)∗[hf i])) x).toReal) =
      (({}^[(1 : PosReal)] (f i)) x).toReal := by
  obtain ⟨h1, h2⟩ := unit_moreau_ne_top_ne_bot (hf i) x
  obtain ⟨h3, h4⟩ := unit_moreau_ne_top_ne_bot (gammaZeroConjugate_mem_gammaZero (hf i)) x
  have h := congrArg EReal.toReal
    (congrFun (moreauEnvelope_add_unit_conjugateMoreauEnvelope_eq_halfSquaredNorm (f i) (hf i)) x)
  rw [Pi.add_apply, EReal.toReal_add h1 h2 h3 h4] at h
  have hq : ((halfSquaredNorm : H → Set.Ioi (⊥ : EReal)).asEReal x).toReal =
      1 / 2 * ‖x‖ ^ (2 : ℕ) := by
    rw [Function.asEReal_apply, halfSquaredNorm_apply, EReal.toReal_coe]
    ring
  linarith

end

/-- Helper for Corollary 18.20: the quadratic gap of the weighted conjugate Moreau average is the
weighted primal Moreau average. -/
lemma halfSquaredNorm_sub_weightedConjugateMoreauAverage_eq_weightedPrimalMoreauAverage
    (hα_sum : ∑ i, α i = 1) :
    (fun x : H ↦
      (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) - weightedConjugateMoreauAverage f hf α x) =
      weightedPrimalMoreauAverage f α := by
  funext x
  calc (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) - weightedConjugateMoreauAverage f hf α x =
        ∑ i, α i * ((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) -
          (({}^[(1 : PosReal)] ((f i)∗[hf i])) x).toReal) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_sum, one_mul]
    _ = weightedPrimalMoreauAverage f α x := Finset.sum_congr rfl fun i _ ↦ by
        rw [halfSquaredNorm_sub_unit_conjugateMoreau_eq_unit_moreau f hf i x]

include hf in
/-- Helper for Corollary 18.20: the weighted primal Moreau average of functions `f_i ∈ Γ₀(H)` is
convex. -/
lemma convexOn_weightedPrimalMoreauAverage
    (hα_nonneg : ∀ i, 0 ≤ α i) :
    _root_.ConvexOn ℝ Set.univ (weightedPrimalMoreauAverage f α) :=
  convexOn_univ_weighted_sum (unit_moreau_convexOn f hf) hα_nonneg

/-- Helper for Corollary 18.20: if the quadratic gap `q - g` is convex, then the shifted
conjugate `g* - q` lies in `Γ₀(H)`. -/
lemma shifted_conjugate_mem_gammaZero_of_halfSquared_gap_convex
    (g : H → ℝ) (hcont : Continuous g) (hconv : _root_.ConvexOn ℝ Set.univ g)
    (hgap_conv : _root_.ConvexOn ℝ Set.univ
      (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) - g x)) :
    conjugateSubInvHalfSquaredNorm g (1 : PosReal) ∈ Γ₀(H) :=
  conjugateSubInvHalfSquaredNorm_mem_gammaZero_of_halfSquaredNorm_sub_convex g hcont hconv
    (1 : PosReal) hgap_conv

section
omit [Fintype I]

/-- Helper for Corollary 18.20: each unit Moreau summand of `f_i^*` is convex. -/
lemma unit_conjugate_moreau_convexOn (i : I) :
    _root_.ConvexOn ℝ Set.univ
      (fun x : H ↦ (({}^[(1 : PosReal)] ((f i)∗[hf i])) x).toReal) :=
  convexOn_toReal_unit_moreauEnvelope (gammaZeroConjugate_mem_gammaZero (hf i))

/-- Helper for Corollary 18.20: the unit Moreau envelope of `f_i^*` has derivative
`Prox[f_i]` at every point. -/
lemma unit_conjugate_moreau_hasFDerivAt (i : I) (x : H) :
    HasFDerivAt
      (fun y : H ↦ (({}^[(1 : PosReal)] ((f i)∗[hf i])) y).toReal)
      (InnerProductSpace.toDual ℝ H (Prox[f i, hf i] x)) x := by
  rw [proximityOperator_eq_gradient_unit_conjugateMoreauEnvelope_of_mem_gammaZero (hf i)]
  exact (moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero_local _
    (gammaZeroConjugate_mem_gammaZero (hf i)) 1 x).differentiableAt.hasGradientAt.hasFDerivAt

end

/-- Helper for Corollary 18.20: differentiating the weighted finite sum termwise yields the
expected weighted sum of proximal operators. -/
lemma hasFDerivAt_weightedConjugateMoreauAverage (x : H) :
    HasFDerivAt (weightedConjugateMoreauAverage f hf α)
      (InnerProductSpace.toDual ℝ H (∑ i, α i • Prox[f i, hf i] x)) x := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (unit_conjugate_moreau_hasFDerivAt f hf i x).const_mul (α i)
  refine hsum.congr_fderiv ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, RCLike.conj_to_real]

section
omit [CompleteSpace H]

/-- Helper for Corollary 18.20: a finite convex combination of `1`-Lipschitz maps is again
`1`-Lipschitz. -/
lemma lipschitzWith_weighted_sum_fintype
    (T : I → H → H) (hT : ∀ i, LipschitzWith 1 (T i))
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    LipschitzWith 1 (fun x : H ↦ ∑ i, α i • T i x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, NNReal.coe_one, one_mul, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (α i • T i x - α i • T i y)‖ ≤ ∑ i, ‖α i • T i x - α i • T i y‖ := norm_sum_le _ _
    _ ≤ ∑ i, α i * dist x y := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hα_nonneg i), ← dist_eq_norm]
        have h := (hT i).dist_le_mul x y
        rw [NNReal.coe_one, one_mul] at h
        exact mul_le_mul_of_nonneg_left h (hα_nonneg i)
    _ = dist x y := by rw [← Finset.sum_mul, hα_sum, one_mul]

end

-- Proof sketch: differentiate the finite weighted sum termwise and apply Proposition 12.30 to
-- each unit Moreau envelope `{}^[1] (f_i^*)`.
/-- The gradient of `weightedConjugateMoreauAverage` is the finite weighted sum of the proximity
operators of the original functions. -/
theorem gradient_weightedConjugateMoreauAverage_eq_weightedSum_proximityOperator :
    ∇ (weightedConjugateMoreauAverage f hf α) =
      fun x ↦ ∑ i, α i • Prox[f i, hf i] x :=
  funext fun x ↦
    (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_weightedConjugateMoreauAverage f hf α x)).gradient

-- Proof sketch: Proposition 12.30 gives a gradient formula termwise for the unit Moreau
-- envelopes of the conjugates `f_i^*`, and finite sums of differentiable functions are
-- differentiable.
/-- The weighted Moreau-average potential is Fréchet differentiable. -/
theorem differentiable_weightedConjugateMoreauAverage :
    Differentiable ℝ (weightedConjugateMoreauAverage f hf α) := fun x ↦
  (hasFDerivAt_weightedConjugateMoreauAverage f hf α x).differentiableAt

-- Proof sketch: each unit Moreau envelope `{}^[1] (f_i^*)` is convex, and a nonnegative weighted
-- finite sum of convex functions remains convex.
/-- If the coefficients are nonnegative, then `weightedConjugateMoreauAverage` is convex. -/
theorem convexOn_weightedConjugateMoreauAverage
    (hα_nonneg : ∀ i, 0 ≤ α i) :
    _root_.ConvexOn ℝ Set.univ (weightedConjugateMoreauAverage f hf α) :=
  convexOn_univ_weighted_sum (unit_conjugate_moreau_convexOn f hf) hα_nonneg

-- Proof sketch: Proposition 12.28 makes each proximity operator `Prox[f i, hf i]` nonexpansive,
-- the gradient formula above identifies `∇ weightedConjugateMoreauAverage` with their weighted
-- sum, and the convex-combination hypotheses make that sum `1`-Lipschitz.
/-- If the coefficients form a finite convex combination, then the gradient of
`weightedConjugateMoreauAverage` is `1`-Lipschitz. -/
theorem lipschitzWith_one_gradient_weightedConjugateMoreauAverage
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    LipschitzWith 1 (∇ (weightedConjugateMoreauAverage f hf α)) := by
  rw [gradient_weightedConjugateMoreauAverage_eq_weightedSum_proximityOperator]
  refine lipschitzWith_weighted_sum_fintype α (fun i ↦ Prox[f i, hf i]) (fun i ↦ ?_)
    hα_nonneg hα_sum
  have hunit : (fun x : H ↦ Prox[(1 : PosReal), f i, hf i] x) = Prox[f i, hf i] :=
    unit_scaledProx_eq_prox (f i) (hf i)
  rw [← hunit]
  exact lipschitzWith_one_of_firmlyNonexpansive
    (scaled_proximityOperator_firmlyNonexpansive_of_mem_gammaZero_local (f i) (hf i) (1 : PosReal))

/-- Helper for Corollary 18.20: clause `(ix)` of Theorem 18.15 specialized to the weighted
conjugate-Moreau potential at `β = 1`, proved directly from Chapters 12 and 14. -/
lemma weightedConjugateMoreauAverage_clause_ix
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    weightedMoreauAverageShiftedConjugate f hf α ∈ Γ₀(H) ∧
      (∀ hgamma : weightedMoreauAverageShiftedConjugate f hf α ∈ Γ₀(H),
        ∇ (weightedConjugateMoreauAverage f hf α) =
          fun x ↦ Prox[(1 : PosReal), weightedMoreauAverageShiftedConjugate f hf α, hgamma]
            ((1 : ℝ) • x)) := by
  have hcont := (differentiable_weightedConjugateMoreauAverage f hf α).continuous
  have hconv := convexOn_weightedConjugateMoreauAverage f hf α hα_nonneg
  -- The quadratic gap is the weighted primal average, which is convex.
  have hgap := convexOn_weightedPrimalMoreauAverage f hf α hα_nonneg
  rw [← halfSquaredNorm_sub_weightedConjugateMoreauAverage_eq_weightedPrimalMoreauAverage f hf α
    hα_sum] at hgap
  exact ⟨shifted_conjugate_mem_gammaZero_of_halfSquared_gap_convex _ hcont hconv hgap,
    fun hgamma ↦ (shifted_conjugate_prox_formulas_of_mem_gammaZero _ hcont hconv
      (1 : PosReal) hgamma).1⟩

-- Proof sketch: the weighted quadratic gap is a convex weighted sum of unit Moreau envelopes of
-- the original functions, so Proposition 14.2 upgrades the shifted conjugate to a `Γ₀(H)` owner.
/-- The shifted conjugate
`(∑ i, α i (f_i^* □ q))^* - q`, encoded by
`weightedMoreauAverageShiftedConjugate f hf α`,
belongs to `Γ₀(H)` when the coefficients form a finite convex combination. -/
theorem weightedMoreauAverageShiftedConjugate_mem_gammaZero
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    weightedMoreauAverageShiftedConjugate f hf α ∈ Γ₀(H) :=
  (weightedConjugateMoreauAverage_clause_ix
    (f := f) (hf := hf) (α := α) hα_nonneg hα_sum).1

/-- Corollary 18.20: for a finite family `(f_i)` in `Γ₀(H)` and nonnegative coefficients `α i`
with `∑ i, α i = 1`, the convex combination `∑ i, α i Prox_{f_i}` is the proximity operator of
`h = (∑ i, α i (f_i^* □ q))^* - q`, encoded by
`weightedMoreauAverageShiftedConjugate f hf α`. -/
theorem weightedSum_proximityOperator_eq_proximityOperator_shiftedConjugate
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1) :
    (fun x ↦ ∑ i, α i • Prox[f i, hf i] x) =
      Prox[
        weightedMoreauAverageShiftedConjugate f hf α,
        weightedMoreauAverageShiftedConjugate_mem_gammaZero
          f hf α hα_nonneg hα_sum] := by
  have hprox :=
    (weightedConjugateMoreauAverage_clause_ix
      (f := f) (hf := hf) (α := α) hα_nonneg hα_sum).2
      (weightedMoreauAverageShiftedConjugate_mem_gammaZero
        (f := f) (hf := hf) (α := α) hα_nonneg hα_sum)
  -- Rewrite the gradient formula from clause `(ix)` using the explicit weighted gradient identity.
  rw [← gradient_weightedConjugateMoreauAverage_eq_weightedSum_proximityOperator
    (f := f) (hf := hf) (α := α)]
  simpa [weightedMoreauAverageShiftedConjugate, scaledProximityOperator, one_smul] using hprox

end StrongerDifferentiabilityNotions

end ERealFunction
