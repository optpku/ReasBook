/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_22
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Remark_12_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Proposition_13_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Definition_14_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Proposition_14_7
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Remark_16_28
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Corollary_14_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Corollary_18_20

open scoped BigOperators InnerProductSpace

noncomputable section

universe u v

namespace ERealFunction

section StrongerDifferentiabilityNotions

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {I : Type v} [Fintype I]

/-- Helper for Remark 18 21: the unit Moreau envelope of a `Γ₀(H)` function never attains
either `+∞` or `-∞`. -/
lemma unitMoreauEnvelope_ne_top_ne_bot_of_mem_gammaZero
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (x : H) :
    ({}^[(1 : PosReal)] f) x ≠ ⊤ ∧ ({}^[(1 : PosReal)] f) x ≠ ⊥ := by
  have hvalue :
      ({}^[(1 : PosReal)] f) x =
        (f (Prox[(1 : PosReal), f, hf] x) : EReal) +
          ((((‖x - Prox[(1 : PosReal), f, hf] x‖ ^ 2) / (2 * (((1 : PosReal) : ℝ))) : ℝ) : EReal)) := by
    exact
      moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero
        (f := f) (hf := hf) (γ := (1 : PosReal)) (x := x)
  constructor
  · rcases hf.2.nonempty with ⟨y, hy⟩
    have hupper :
        ({}^[(1 : PosReal)] f) x ≤
          (f y : EReal) +
            ((((1 / (2 * (((1 : PosReal) : ℝ)))) * ‖x - y‖ ^ 2 : ℝ) : EReal)) := by
      rw [moreauEnvelope_apply]
      exact iInf_le _ y
    exact ne_of_lt (lt_of_le_of_lt hupper <| by
      exact EReal.add_lt_top (ne_of_lt (mem_effectiveDomain_iff.mp hy)) (EReal.coe_ne_top _))
  · rw [hvalue]
    exact EReal.add_ne_bot_iff.2 ⟨ne_of_gt (f (Prox[(1 : PosReal), f, hf] x)).2, EReal.coe_ne_bot _⟩

/-- Helper for Remark 18 21: the conjugate of `Θ(f, g)` is the half-sum of the unit Moreau
envelopes of the conjugates of `f` and `g`. -/
lemma conjugate_proximal_average_theta_eq_half_sum_shifted_conjugates
    (f g : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H)) :
    (proximal_average_theta f g hf hg)∗ =
      fun u : H ↦
        ((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate f hf)) u +
          ((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate g hg)) u := by
  let α : Set.Ioi (0 : ℝ) := ⟨(1 / 2 : ℝ), by simpa using one_half_pos⟩
  have hcore_conj :
      (proximal_average_theta_core f g hf hg).asEReal∗ =
        (f + halfSquaredNorm).asEReal∗ + (g + halfSquaredNorm).asEReal∗ := by
    have hcore_eq :
        (proximal_average_theta_core f g hf hg).asEReal =
          ((f + halfSquaredNorm : H → Set.Ioi (⊥ : EReal)) □
            (g + halfSquaredNorm : H → Set.Ioi (⊥ : EReal))) := rfl
    rw [hcore_eq]
    exact conjugate_infimalConvolution_eq
      (f + halfSquaredNorm : H → Set.Ioi (⊥ : EReal))
      (g + halfSquaredNorm : H → Set.Ioi (⊥ : EReal))
  have hf_conj :
      (f + halfSquaredNorm).asEReal∗ = {}^[(1 : PosReal)] (gammaZeroConjugate f hf) :=
    conjugate_add_halfSquaredNorm_eq_unitMoreauEnvelope_gammaZeroConjugate f hf
  have hg_conj :
      (g + halfSquaredNorm).asEReal∗ = {}^[(1 : PosReal)] (gammaZeroConjugate g hg) :=
    conjugate_add_halfSquaredNorm_eq_unitMoreauEnvelope_gammaZeroConjugate g hg
  have hhalf_nonneg : (0 : EReal) ≤ ((α : ℝ) : EReal) := by
    exact_mod_cast (show (0 : ℝ) ≤ (α : ℝ) by exact le_of_lt α.2)
  have htheta_eq :
      proximal_average_theta f g hf hg =
        fun x : H ↦
          ((α : ℝ) : EReal) *
            (proximal_average_theta_core f g hf hg).asEReal (((α : ℝ)⁻¹) • x) := by
    funext x
    simp [proximal_average_theta, α, proximal_average_theta_core, Function.asEReal_apply]
  ext u
  calc
    (proximal_average_theta f g hf hg)∗ u =
        ((α : ℝ) : EReal) * ((proximal_average_theta_core f g hf hg).asEReal∗ u) := by
          rw [htheta_eq]
          simpa using
            congrFun
              (conjugate_pos_smul_precompose_inv_smul
                (f := (proximal_average_theta_core f g hf hg).asEReal)
                α)
              u
    _ = ((α : ℝ) : EReal) *
          (((f + halfSquaredNorm).asEReal∗ + (g + halfSquaredNorm).asEReal∗) u) := by
            rw [hcore_conj]
    _ = ((α : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate f hf)) u +
          ((α : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate g hg)) u := by
            rw [Pi.add_apply, hf_conj, hg_conj,
              EReal.left_distrib_of_nonneg_of_ne_top hhalf_nonneg (EReal.coe_ne_top (α : ℝ))]
    _ = ((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate f hf)) u +
          ((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate g hg)) u := by
            simp [α]

/-- Helper for Remark 18 21: coercing the equal-weight Chapter 18 potential to `EReal` recovers
the half-sum of the unit Moreau envelopes of the Fenchel conjugates. -/
lemma equal_weight_weightedConjugateMoreauAverage_asEReal
    (f₁ f₂ : H → Set.Ioi (⊥ : EReal)) (hf₁ : f₁ ∈ Γ₀(H)) (hf₂ : f₂ ∈ Γ₀(H)) :
    (weightedConjugateMoreauAverage
      ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
      ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).toEReal.asEReal =
      fun x : H ↦
        (((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate f₁ hf₁) x)) +
          (((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate f₂ hf₂) x)) := by
  ext x
  have h₁ :=
    unitMoreauEnvelope_ne_top_ne_bot_of_mem_gammaZero
      (gammaZeroConjugate f₁ hf₁) (gammaZeroConjugate_mem_gammaZero hf₁) x
  have h₂ :=
    unitMoreauEnvelope_ne_top_ne_bot_of_mem_gammaZero
      (gammaZeroConjugate f₂ hf₂) (gammaZeroConjugate_mem_gammaZero hf₂) x
  rcases h₁ with ⟨h₁_top, h₁_bot⟩
  rcases h₂ with ⟨h₂_top, h₂_bot⟩
  -- Expand the `Fin 2` sum and convert the finite unit-envelope values back from `toReal`.
  simp [weightedConjugateMoreauAverage, Fin.sum_univ_two, Function.asEReal,
    Function.toEReal_apply, EReal.coe_add, EReal.coe_mul, EReal.coe_toReal h₁_top h₁_bot,
    EReal.coe_toReal h₂_top h₂_bot]

/-- Remark 18 21: the equal-weight specialization of `(18.40)`, viewed in the canonical
`]-∞, +∞]`-valued packaging, is exactly the proximal average `pav(f₁, f₂)`. -/
theorem equalWeight_shiftedConjugate_eq_proximalAverage
    (f₁ f₂ : H → Set.Ioi (⊥ : EReal)) (hf₁ : f₁ ∈ Γ₀(H)) (hf₂ : f₂ ∈ Γ₀(H)) :
    weightedMoreauAverageShiftedConjugate
        ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
        ![(1 / 2 : ℝ), (1 / 2 : ℝ)] =
      properIoi (pav(f₁, f₂)) (isProper_proximalAverage f₁ f₂ hf₁ hf₂) := by
  let θpack : H → Set.Ioi (⊥ : EReal) := proximal_average_theta_packaged f₁ f₂ hf₁ hf₂
  have hθpack : θpack ∈ Γ₀(H) := by
    simpa [θpack] using proximal_average_theta_mem_gammaZero f₁ f₂ hf₁ hf₂
  have hθpack_apply :
      θpack.asEReal = proximal_average_theta f₁ f₂ hf₁ hf₂ := by
    simpa [θpack] using proximal_average_theta_packaged_asEReal f₁ f₂ hf₁ hf₂
  have hweighted :
      (weightedConjugateMoreauAverage
        ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
        ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).toEReal.asEReal =
        (proximal_average_theta f₁ f₂ hf₁ hf₂)∗ := by
    calc
      (weightedConjugateMoreauAverage
        ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
        ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).toEReal.asEReal =
          fun x : H ↦
            (((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate f₁ hf₁) x)) +
              (((1 / 2 : ℝ) : EReal) * ({}^[(1 : PosReal)] (gammaZeroConjugate f₂ hf₂) x)) := by
            exact equal_weight_weightedConjugateMoreauAverage_asEReal f₁ f₂ hf₁ hf₂
      _ = (proximal_average_theta f₁ f₂ hf₁ hf₂)∗ := by
            symm
            exact conjugate_proximal_average_theta_eq_half_sum_shifted_conjugates
              f₁ f₂ hf₁ hf₂
  have hweighted_conj :
      ((weightedConjugateMoreauAverage
        ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
        ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).toEReal.asEReal)∗ =
        (proximal_average_theta f₁ f₂ hf₁ hf₂)∗∗ :=
    congrArg (fun φ : H → EReal ↦ φ∗) hweighted
  have htheta_biconj :
      (proximal_average_theta f₁ f₂ hf₁ hf₂)∗∗ =
        proximal_average_theta f₁ f₂ hf₁ hf₂ := by
    calc
      (proximal_average_theta f₁ f₂ hf₁ hf₂)∗∗ = θpack.asEReal∗∗ := by
        rw [hθpack_apply]
      _ = θpack.asEReal := by
            simpa using biconjugate_eq_of_mem_gammaZero hθpack
      _ = proximal_average_theta f₁ f₂ hf₁ hf₂ := hθpack_apply
  funext x
  apply Subtype.ext
  -- Identify both sides with the same theta owner and then remove the common quadratic shift.
  calc
    (weightedMoreauAverageShiftedConjugate
      ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
      ![(1 / 2 : ℝ), (1 / 2 : ℝ)] x : EReal) =
        (((weightedConjugateMoreauAverage
          ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
          ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).toEReal.asEReal)∗ x) - halfSquaredNorm.asEReal x := by
            simp
    _ = (proximal_average_theta f₁ f₂ hf₁ hf₂) x - halfSquaredNorm.asEReal x := by
          calc
            (((weightedConjugateMoreauAverage
              ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
              ![(1 / 2 : ℝ), (1 / 2 : ℝ)]).toEReal.asEReal)∗ x) - halfSquaredNorm.asEReal x =
                ((proximal_average_theta f₁ f₂ hf₁ hf₂)∗∗ x) - halfSquaredNorm.asEReal x := by
                  rw [congrFun hweighted_conj x]
            _ = (proximal_average_theta f₁ f₂ hf₁ hf₂) x - halfSquaredNorm.asEReal x := by
                  rw [congrFun htheta_biconj x]
    _ = pav(f₁, f₂) x := by
          simpa using
            (congrFun (proximal_average_eq_theta_sub_halfSquaredNorm f₁ f₂ hf₁ hf₂) x).symm

/-- Evaluating the equal-weight specialization of `(18.40)` recovers the proximal average
pointwise. -/
@[simp] theorem equalWeight_shiftedConjugate_eq_proximalAverage_apply
    (f₁ f₂ : H → Set.Ioi (⊥ : EReal)) (hf₁ : f₁ ∈ Γ₀(H)) (hf₂ : f₂ ∈ Γ₀(H)) (x : H) :
    (weightedMoreauAverageShiftedConjugate
      ![f₁, f₂] (Fin.forall_fin_two.2 ⟨hf₁, hf₂⟩)
      ![(1 / 2 : ℝ), (1 / 2 : ℝ)] x : EReal) =
      pav(f₁, f₂) x := by
  -- Evaluate the function equality from Remark 18.21 at the point `x`.
  exact congrArg (fun z : Set.Ioi (⊥ : EReal) ↦ (z : EReal))
    (congrFun (equalWeight_shiftedConjugate_eq_proximalAverage f₁ f₂ hf₁ hf₂) x)

end StrongerDifferentiabilityNotions

end ERealFunction
