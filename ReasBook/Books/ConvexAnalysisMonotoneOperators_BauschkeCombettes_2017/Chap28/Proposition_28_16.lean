/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Lemma_2_51
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap05.Example_5_18
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_9
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap14.Remark_14_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Corollary_18_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Proposition_19_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap28.Corollary_28_9

open Filter
open scoped Gradient InnerProductSpace Pointwise Topology

noncomputable section

universe u v

namespace ERealFunction

section ProximalCompositePrimalDualAlgorithm

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The relaxation bound `δ = 2 - γ ‖L‖² / 2` from Proposition 28.16. -/
def proximalCompositePrimalDualRelaxationBound
    (γ : PosReal) (L : H →L[ℝ] K) : ℝ :=
  2 - (γ : ℝ) * ‖L‖ ^ (2 : ℕ) / 2

omit [CompleteSpace H] [CompleteSpace K] in
/-- Expanding `proximalCompositePrimalDualRelaxationBound γ L` gives the textbook formula
`2 - γ ‖L‖² / 2`. -/
@[simp] theorem proximalCompositePrimalDualRelaxationBound_eq
    (γ : PosReal) (L : H →L[ℝ] K) :
    proximalCompositePrimalDualRelaxationBound γ L = 2 - (γ : ℝ) * ‖L‖ ^ (2 : ℕ) / 2 := rfl

/-- A pair of sequences `x` and `v` satisfies the primal-dual recursion `(28.58)` for the
proximal composite problem attached to `φ`, `ψ`, `z`, `r`, `L`, `γ`, `lam`, and `v0`. -/
structure IsProximalCompositePrimalDualOrbit
    {φ : H → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(H))
    {ψ : K → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(K))
    (z : H) (r : K) (L : H →L[ℝ] K) (γ : PosReal) (lam : ℕ → ℝ) (v0 : K)
    (x : ℕ → H) (v : ℕ → K) : Prop where
  /-- The dual orbit starts at the prescribed point `v0`. -/
  v_zero : v 0 = v0
  /-- The primal iterate is `x_n = Prox_φ(z - L^* v_n)`. -/
  x_eq : ∀ n : ℕ, x n = Prox[φ, hφ] (z - L.adjoint (v n))
  /-- The relaxed forward-backward step is
  `v_(n+1) = v_n + λ_n (Prox_(γ ψ^*)(v_n + γ (L x_n - r)) - v_n)`. -/
  v_succ_eq : ∀ n : ℕ,
    v (n + 1) =
      v n +
        lam n •
          (Prox[γ, ψ∗[hψ], gammaZeroConjugate_mem_gammaZero hψ]
              (v n + (γ : ℝ) • (L (x n) - r)) -
            v n)

section Helpers

variable {φ : H → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(H))
variable {ψ : K → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(K))
variable (z : H) (r : K) (L : H →L[ℝ] K)

/-- Helper for Proposition 28.16: the smooth part `v ↦ ¹(φ^*)(z - L^* v) + ⟪v, r⟫` of the dual
objective, where `¹(φ^*)` is the Moreau envelope of the conjugate. -/
private def dualSmoothPart (v : K) : ℝ :=
  (({}^[(1 : PosReal)] (φ∗[hφ])) (z - L.adjoint v)).toReal + ⟪v, r⟫_ℝ

/-- Helper for Proposition 28.16: the unit Moreau envelope of `φ^*` is differentiable with
gradient `Prox_φ`. -/
private lemma hasFDerivAt_conjugateEnvelope (x : H) :
    HasFDerivAt (fun y : H ↦ (({}^[(1 : PosReal)] (φ∗[hφ])) y).toReal)
      (InnerProductSpace.toDual ℝ H (Prox[φ, hφ] x)) x :=
  unit_conjugate_moreau_hasFDerivAt (I := Unit) (fun _ ↦ φ) (fun _ ↦ hφ) () x

/-- Helper for Proposition 28.16: the unit Moreau envelope of `φ^*` is convex. -/
private lemma convexOn_conjugateEnvelope :
    _root_.ConvexOn ℝ Set.univ (fun y : H ↦ (({}^[(1 : PosReal)] (φ∗[hφ])) y).toReal) :=
  unit_conjugate_moreau_convexOn (I := Unit) (fun _ ↦ φ) (fun _ ↦ hφ) ()

/-- Helper for Proposition 28.16: the smooth part has gradient `v ↦ r - L (Prox_φ(z - L^* v))`. -/
private lemma hasGradientAt_dualSmoothPart (v : K) :
    HasGradientAt (dualSmoothPart hφ z r L) (r - L (Prox[φ, hφ] (z - L.adjoint v))) v := by
  have haff : HasFDerivAt (fun w : K ↦ z - L.adjoint w) (-L.adjoint) v :=
    L.adjoint.hasFDerivAt.const_sub z
  have hinner : HasFDerivAt (fun w : K ↦ ⟪w, r⟫_ℝ) (InnerProductSpace.toDual ℝ K r) v := by
    refine ((InnerProductSpace.toDual ℝ K r).hasFDerivAt (x := v)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun w ↦ by
      rw [InnerProductSpace.toDual_apply_apply]
      exact real_inner_comm _ _
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasFDerivAt_conjugateEnvelope hφ (z - L.adjoint v)).comp v haff).add
    hinner).congr_fderiv ?_
  ext w
  change ⟪Prox[φ, hφ] (z - L.adjoint v), -L.adjoint w⟫_ℝ + ⟪r, w⟫_ℝ =
    ⟪r - L (Prox[φ, hφ] (z - L.adjoint v)), w⟫_ℝ
  rw [inner_neg_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Helper for Proposition 28.16: the smooth part is convex. -/
private lemma convexOn_dualSmoothPart :
    _root_.ConvexOn ℝ Set.univ (dualSmoothPart hφ z r L) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  have hcomb : z - L.adjoint (a • v + b • w) =
      a • (z - L.adjoint v) + b • (z - L.adjoint w) := by
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
    nth_rewrite 1 [← one_smul ℝ z]
    rw [← hab, add_smul]
    abel
  have h := (convexOn_conjugateEnvelope hφ).2 (Set.mem_univ (z - L.adjoint v))
    (Set.mem_univ (z - L.adjoint w)) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold dualSmoothPart
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith

/-- Helper for Proposition 28.16: the proximity operator satisfies the firm inequality. -/
private lemma prox_norm_sq_le_inner (x y : H) :
    ‖Prox[φ, hφ] x - Prox[φ, hφ] y‖ ^ (2 : ℕ) ≤
      ⟪Prox[φ, hφ] x - Prox[φ, hφ] y, x - y⟫_ℝ := by
  have h := firmlyNonexpansive_iff_norm_sq_le_inner.1
    (scaled_proximityOperator_firmlyNonexpansive_of_mem_gammaZero_local φ hφ 1) x y
  rwa [show Prox[φ, hφ] = fun x : H ↦ Prox[(1 : PosReal), φ, hφ] x from
    (unit_scaledProx_eq_prox φ hφ).symm]

/-- Helper for Proposition 28.16: the proximity operator is nonexpansive. -/
private lemma prox_norm_sub_le (x y : H) :
    ‖Prox[φ, hφ] x - Prox[φ, hφ] y‖ ≤ ‖x - y‖ := by
  have h := (prox_norm_sq_le_inner hφ x y).trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (Prox[φ, hφ] x - Prox[φ, hφ] y)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · rw [pow_two] at h
    exact le_of_mul_le_mul_left h h0

/-- Helper for Proposition 28.16: the gradient of the smooth part is `‖L‖²`-Lipschitz. -/
private lemma lipschitzWith_gradient_dualSmoothPart (β : PosReal)
    (hβ : ((β : ℝ))⁻¹ = ‖L‖ ^ (2 : ℕ)) :
    LipschitzWith (Real.toNNReal ((β : ℝ)⁻¹)) (∇ (dualSmoothPart hφ z r L)) := by
  refine LipschitzWith.of_dist_le_mul fun v w ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, (hasGradientAt_dualSmoothPart hφ z r L v).gradient,
    (hasGradientAt_dualSmoothPart hφ z r L w).gradient,
    Real.coe_toNNReal _ (inv_nonneg.2 β.2.le), hβ]
  have hdiff : r - L (Prox[φ, hφ] (z - L.adjoint v)) - (r - L (Prox[φ, hφ] (z - L.adjoint w))) =
      L (Prox[φ, hφ] (z - L.adjoint w) - Prox[φ, hφ] (z - L.adjoint v)) := by
    rw [map_sub]
    abel
  have hadj : z - L.adjoint w - (z - L.adjoint v) = L.adjoint (v - w) := by
    rw [map_sub]
    abel
  rw [hdiff]
  calc ‖L (Prox[φ, hφ] (z - L.adjoint w) - Prox[φ, hφ] (z - L.adjoint v))‖
      ≤ ‖L‖ * ‖Prox[φ, hφ] (z - L.adjoint w) - Prox[φ, hφ] (z - L.adjoint v)‖ :=
        L.le_opNorm _
    _ ≤ ‖L‖ * (‖L‖ * ‖v - w‖) := by
        refine mul_le_mul_of_nonneg_left ((prox_norm_sub_le hφ _ _).trans ?_) (norm_nonneg L)
        rw [hadj]
        refine (L.adjoint.le_opNorm _).trans_eq ?_
        rw [LinearIsometryEquiv.norm_map]
    _ = ‖L‖ ^ (2 : ℕ) * ‖v - w‖ := by ring

/-- Helper for Proposition 28.16: the dual objective of Proposition 19.5 is the sum of `ψ^*` and
the smooth part. -/
private lemma dualObjective_eq_conjugate_add_smooth :
    ((ψ∗[hψ]) + (dualSmoothPart hφ z r L).toEReal).asEReal =
      proximalCompositeDualObjective φ ψ hψ z r L := by
  funext v
  have hfin := unit_moreau_ne_top_ne_bot hφ (z - L.adjoint v)
  have hsplit := halfSquaredNorm_sub_unit_conjugateMoreau_eq_unit_moreau (I := Unit)
    (fun _ ↦ φ) (fun _ ↦ hφ) () (z - L.adjoint v)
  change (ψ∗[hψ] v : EReal) + ((dualSmoothPart hφ z r L v : ℝ) : EReal) =
    ((((1 / 2 : ℝ) * ‖z - L.adjoint v‖ ^ 2 : ℝ) : EReal) -
      ({}^[(1 : PosReal)] φ) (z - L.adjoint v)) + (ψ∗[hψ] v : EReal) + ((⟪v, r⟫_ℝ : ℝ) : EReal)
  have hreal : (1 / 2 : ℝ) * ‖z - L.adjoint v‖ ^ 2 -
      (({}^[(1 : PosReal)] φ) (z - L.adjoint v)).toReal =
        (({}^[(1 : PosReal)] (φ∗[hφ])) (z - L.adjoint v)).toReal := by
    linarith
  rw [← EReal.coe_toReal hfin.1 hfin.2, ← EReal.coe_sub, hreal, add_comm _ (ψ∗[hψ] v : EReal),
    add_assoc, ← EReal.coe_add]
  rfl

end Helpers

section DualForwardBackward

variable {φ : H → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(H))
variable {ψ : K → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(K))
variable (z : H) (r : K) (L : H →L[ℝ] K)
variable (γ : PosReal) (hγ : (γ : ℝ) < 2 / ‖L‖ ^ (2 : ℕ)) (lam : ℕ → ℝ)

include hγ in
omit [CompleteSpace H] [CompleteSpace K] in
/-- Helper for Proposition 28.16: the step-size condition forces `L ≠ 0`. -/
private lemma norm_pow_two_pos_of_stepSize_lt : 0 < ‖L‖ ^ (2 : ℕ) := by
  rcases (norm_nonneg L).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero, div_zero] at hγ
    exact absurd hγ (not_lt.2 γ.2.le)
  · positivity

omit [CompleteSpace H] [CompleteSpace K] in
/-- Helper for Proposition 28.16: relaxation parameters that stay away from `0` and `δ` satisfy
the divergence condition of Corollary 28.9. -/
private lemma tendsto_sum_relaxation_atTop {δ : ℝ} (hlam : ∀ n : ℕ, lam n ∈ Set.Ioo (0 : ℝ) δ)
    (hlam_inf : 0 < sInf (Set.range lam)) (hlam_sup : sSup (Set.range lam) < δ) :
    Tendsto (fun N : ℕ ↦ (Finset.range N).sum (fun n : ℕ ↦ lam n * (δ - lam n))) atTop atTop := by
  have hlow : ∀ n, sInf (Set.range lam) ≤ lam n := fun n ↦
    csInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (hlam k).1.le⟩ ⟨n, rfl⟩
  have hupp : ∀ n, lam n ≤ sSup (Set.range lam) := fun n ↦
    le_csSup ⟨δ, by rintro _ ⟨k, rfl⟩; exact (hlam k).2.le⟩ ⟨n, rfl⟩
  have hc : 0 < sInf (Set.range lam) * (δ - sSup (Set.range lam)) :=
    mul_pos hlam_inf (sub_pos.2 hlam_sup)
  refine tendsto_atTop_mono (fun N ↦ ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
  calc (N : ℝ) * (sInf (Set.range lam) * (δ - sSup (Set.range lam)))
      = (Finset.range N).sum
          (fun _ ↦ sInf (Set.range lam) * (δ - sSup (Set.range lam))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun n _ ↦
        mul_le_mul (hlow n) (by linarith [hupp n]) (sub_pos.2 hlam_sup).le (hlam n).1.le

/-- Helper for Proposition 28.16: the dual sequence of `(28.58)` is a forward-backward orbit for
`ψ^*` and the smooth part of the dual objective. -/
private lemma isForwardBackwardOrbit_dual {v0 : K} {x : ℕ → H} {v : ℕ → K}
    (hOrbit : IsProximalCompositePrimalDualOrbit hφ hψ z r L γ lam v0 x v) :
    IsRelaxedForwardBackwardProximalGradientOrbit (gammaZeroConjugate_mem_gammaZero hψ)
      (dualSmoothPart hφ z r L) γ lam v0 v (fun n ↦ v n + (γ : ℝ) • (L (x n) - r)) where
  x_zero := hOrbit.v_zero
  y_eq n := by
    rw [(hasGradientAt_dualSmoothPart hφ z r L (v n)).gradient, ← hOrbit.x_eq n,
      ← neg_sub (L (x n)) r, smul_neg, sub_neg_eq_add]
  x_succ_eq n := hOrbit.v_succ_eq n

end DualForwardBackward

/-- Proposition 28.16 (1): let `φ ∈ Γ₀(H)`, let `ψ ∈ Γ₀(K)`, let `z ∈ H`, let `r ∈ K`, and let
`L : H →L[ℝ] K` satisfy `r ∈ sri (L '' effectiveDomain φ - effectiveDomain ψ)`. Let
`γ ∈ ]0, 2 / ‖L‖²[`, set `δ = 2 - γ ‖L‖² / 2`, let `(λ_n)` lie in `]0, δ[` with
`0 < sInf (Set.range lam)` and `sSup (Set.range lam) < δ`, and let `(x_n, v_n)` satisfy `(28.58)`.
Then `v_n` converges weakly to a dual solution `vbar`, and the unique primal solution `xbar`
satisfies `xbar = Prox_φ (z - L^* vbar)`. The primal and dual argmin sets use the canonical
Chapter 19 owners `proximalCompositePrimalObjective` and `proximalCompositeDualObjective`. -/
theorem proximalCompositePrimalDual_exists_weakDualLimit
    {φ : H → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(H))
    {ψ : K → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(K))
    (z : H) (r : K) (L : H →L[ℝ] K)
    (hsri : r ∈ Set.strongRelativeInterior (L '' effectiveDomain φ - effectiveDomain ψ))
    (γ : PosReal) (hγ : (γ : ℝ) < 2 / ‖L‖ ^ (2 : ℕ))
    (lam : ℕ → ℝ)
    (hlam :
      ∀ n : ℕ, lam n ∈ Set.Ioo (0 : ℝ) (proximalCompositePrimalDualRelaxationBound γ L))
    (hlam_inf : 0 < sInf (Set.range lam))
    (hlam_sup : sSup (Set.range lam) < proximalCompositePrimalDualRelaxationBound γ L)
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit : IsProximalCompositePrimalDualOrbit hφ hψ z r L γ lam v0 x v) :
    ∃ xbar ∈ Argmin (proximalCompositePrimalObjective φ ψ z r L),
      ∃ vbar ∈ Argmin (proximalCompositeDualObjective φ ψ hψ z r L),
        Argmin (proximalCompositePrimalObjective φ ψ z r L) = ({xbar} : Set H) ∧
          Tendsto (fun n : ℕ ↦ toWeakSpace ℝ K (v n)) atTop (𝓝 (toWeakSpace ℝ K vbar)) ∧
          xbar = Prox[φ, hφ] (z - L.adjoint vbar) := by
  -- The dual sequence is a forward-backward orbit with `β = 1 / ‖L‖²`.
  have hL := norm_pow_two_pos_of_stepSize_lt L γ hγ
  obtain ⟨β, hβ⟩ : ∃ β : PosReal, (β : ℝ) = 1 / ‖L‖ ^ (2 : ℕ) :=
    ⟨⟨1 / ‖L‖ ^ (2 : ℕ), one_div_pos.2 hL⟩, rfl⟩
  have hβinv : ((β : ℝ))⁻¹ = ‖L‖ ^ (2 : ℕ) := by rw [hβ, one_div, inv_inv]
  have hγβ : (γ : ℝ) < 2 * (β : ℝ) := by rwa [hβ, mul_one_div]
  have hδ : 2 - (γ : ℝ) / (2 * (β : ℝ)) = proximalCompositePrimalDualRelaxationBound γ L := by
    rw [proximalCompositePrimalDualRelaxationBound_eq, hβ]
    field_simp
  obtain ⟨hdual, hprimal⟩ :=
    argmin_proximalCompositeDual_nonempty_and_argmin_primal_eq_singleton_proximityOperator
      hφ hψ z r L hsri
  have hObj := dualObjective_eq_conjugate_add_smooth hφ hψ z r L
  obtain ⟨vbar, hvbar, hweak⟩ := forwardBackwardAlgorithm_exists_weakLimit_mem_argmin
    (gammaZeroConjugate_mem_gammaZero hψ) (dualSmoothPart hφ z r L)
    (convexOn_dualSmoothPart hφ z r L)
    (fun v ↦ (hasGradientAt_dualSmoothPart hφ z r L v).differentiableAt) β γ
    (lipschitzWith_gradient_dualSmoothPart hφ z r L β hβinv) hγβ lam
    (fun n ↦ by rw [hδ]; exact Set.Ioo_subset_Icc_self (hlam n))
    (by rw [hδ]; exact tendsto_sum_relaxation_atTop lam hlam hlam_inf hlam_sup)
    (by rwa [hObj]) v0 (isForwardBackwardOrbit_dual hφ hψ z r L γ lam hOrbit)
  rw [hObj] at hvbar
  have hsingle := hprimal hvbar
  exact ⟨Prox[φ, hφ] (z - L.adjoint vbar), by rw [hsingle]; rfl, vbar, hvbar, hsingle, hweak, rfl⟩

/-- Proposition 28.16 (2): under the hypotheses of Proposition 28.16, the primal iterates
`(x_n)` converge strongly to the unique minimizer `xbar` of
`proximalCompositePrimalObjective φ ψ z r L`. -/
theorem proximalCompositePrimalDual_exists_strongPrimalLimit
    {φ : H → Set.Ioi (⊥ : EReal)} (hφ : φ ∈ Γ₀(H))
    {ψ : K → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(K))
    (z : H) (r : K) (L : H →L[ℝ] K)
    (hsri : r ∈ Set.strongRelativeInterior (L '' effectiveDomain φ - effectiveDomain ψ))
    (γ : PosReal) (hγ : (γ : ℝ) < 2 / ‖L‖ ^ (2 : ℕ))
    (lam : ℕ → ℝ)
    (hlam :
      ∀ n : ℕ, lam n ∈ Set.Ioo (0 : ℝ) (proximalCompositePrimalDualRelaxationBound γ L))
    (hlam_inf : 0 < sInf (Set.range lam))
    (hlam_sup : sSup (Set.range lam) < proximalCompositePrimalDualRelaxationBound γ L)
    (v0 : K) {x : ℕ → H} {v : ℕ → K}
    (hOrbit : IsProximalCompositePrimalDualOrbit hφ hψ z r L γ lam v0 x v) :
    ∃ xbar ∈ Argmin (proximalCompositePrimalObjective φ ψ z r L),
      Argmin (proximalCompositePrimalObjective φ ψ z r L) = ({xbar} : Set H) ∧
        Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨xbar, hxbar, vbar, hvbar, hsingle, hweak, hxv⟩ :=
    proximalCompositePrimalDual_exists_weakDualLimit hφ hψ z r L hsri γ hγ lam hlam hlam_inf
      hlam_sup v0 hOrbit
  refine ⟨xbar, hxbar, hsingle, ?_⟩
  have hL := norm_pow_two_pos_of_stepSize_lt L γ hγ
  obtain ⟨β, hβ⟩ : ∃ β : PosReal, (β : ℝ) = 1 / ‖L‖ ^ (2 : ℕ) :=
    ⟨⟨1 / ‖L‖ ^ (2 : ℕ), one_div_pos.2 hL⟩, rfl⟩
  have hβinv : ((β : ℝ))⁻¹ = ‖L‖ ^ (2 : ℕ) := by rw [hβ, one_div, inv_inv]
  have hγβ : (γ : ℝ) < 2 * (β : ℝ) := by rwa [hβ, mul_one_div]
  have hδ : 2 - (γ : ℝ) / (2 * (β : ℝ)) = proximalCompositePrimalDualRelaxationBound γ L := by
    rw [proximalCompositePrimalDualRelaxationBound_eq, hβ]
    field_simp
  -- The gradients of the smooth part converge strongly, so `L x_n → L x̄`.
  have hgrad := forwardBackwardAlgorithm_gradient_tendsto_of_mem_argmin
    (gammaZeroConjugate_mem_gammaZero hψ) (dualSmoothPart hφ z r L)
    (convexOn_dualSmoothPart hφ z r L)
    (fun v ↦ (hasGradientAt_dualSmoothPart hφ z r L v).differentiableAt) β γ
    (lipschitzWith_gradient_dualSmoothPart hφ z r L β hβinv) hγβ lam
    (fun n ↦ by rw [hδ]; exact Set.Ioo_subset_Icc_self (hlam n))
    (by rw [hδ]; exact tendsto_sum_relaxation_atTop lam hlam hlam_inf hlam_sup)
    v0 (isForwardBackwardOrbit_dual hφ hψ z r L γ lam hOrbit)
    (by rwa [dualObjective_eq_conjugate_add_smooth hφ hψ z r L])
  have hLx : Tendsto (fun n ↦ L xbar - L (x n)) atTop (𝓝 0) := by
    have h := hgrad.sub_const (∇ (dualSmoothPart hφ z r L) vbar)
    rw [sub_self] at h
    refine h.congr fun n ↦ ?_
    rw [(hasGradientAt_dualSmoothPart hφ z r L (v n)).gradient,
      (hasGradientAt_dualSmoothPart hφ z r L vbar).gradient, ← hOrbit.x_eq n, ← hxv]
    abel
  -- Pair the weakly convergent dual sequence with the strongly convergent one.
  have hinner : Tendsto (fun n ↦ ⟪v n, L xbar - L (x n)⟫_ℝ - ⟪vbar, L xbar - L (x n)⟫_ℝ) atTop
      (𝓝 0) := by
    have h1 := tendsto_inner_of_tendsto_weakly_of_tendsto v (fun n ↦ L xbar - L (x n)) vbar 0
      hweak hLx
    have h2 := (tendsto_const_nhds (x := vbar)).inner (𝕜 := ℝ) hLx
    simpa only [inner_zero_right, sub_zero] using h1.sub h2
  -- Firm nonexpansiveness bounds `‖x_n - x̄‖²` by that pairing.
  have hbound : ∀ n, ‖x n - xbar‖ ^ (2 : ℕ) ≤
      ⟪v n, L xbar - L (x n)⟫_ℝ - ⟪vbar, L xbar - L (x n)⟫_ℝ := by
    intro n
    have hfirm := prox_norm_sq_le_inner hφ (z - L.adjoint (v n)) (z - L.adjoint vbar)
    rw [← hOrbit.x_eq n, ← hxv] at hfirm
    refine hfirm.trans_eq ?_
    have hdiff : z - L.adjoint (v n) - (z - L.adjoint vbar) = L.adjoint (vbar - v n) := by
      rw [map_sub]
      abel
    rw [hdiff, ContinuousLinearMap.adjoint_inner_right, map_sub, ← inner_sub_left,
      real_inner_comm, ← neg_sub (v n) vbar, ← neg_sub (L xbar) (L (x n)), inner_neg_neg]
  have hsq : Tendsto (fun n ↦ ‖x n - xbar‖ ^ (2 : ℕ)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ by positivity) hbound hinner
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end ProximalCompositePrimalDualAlgorithm

end ERealFunction
