/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_9
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap07.Proposition_7_16
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Example_12_21
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Example_12_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Corollary_13_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Proposition_19_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap13.Example_13_43

open Set
open scoped InnerProductSpace Pointwise

noncomputable section

universe u v

namespace ERealFunction

section PrimalSolutionsViaDualSolutions

variable {H : Type u} {G : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

variable (K : Set H) (hK_nonempty : K.Nonempty) (hK_closed : IsClosed K)
variable (hK_convex : Convex ℝ K) (hK_cone : IsCone K)
variable {ψ : G → Set.Ioi (⊥ : EReal)} (hψ : ψ ∈ Γ₀(G))
variable (hψ_ph : PositivelyHomogeneous ψ.asEReal)
variable (z : H) (r : G) (L : H →L[ℝ] G)
variable (hsri : r ∈ sri (L '' K - effectiveDomain ψ))

local notation "hK_cheb" =>
  isChebyshev_of_nonempty_isClosed_convex hK_nonempty hK_closed hK_convex

local notation "D" => (∂ ψ) 0
local notation "dualObj" =>
  fun v : G ↦
    (1 / 2 : ℝ) * Metric.infDist (z - L.adjoint v) (Kᵒ⊖) ^ 2 + ⟪v, r⟫_ℝ
local notation "primalObj" =>
  fun x : H ↦
    (ψ (L x - r) : EReal) + (((1 / 2 : ℝ) * ‖x - z‖ ^ 2 : ℝ) : EReal)
local notation "ownerDualObj" =>
  fun v : G ↦
    ((((1 / 2 : ℝ) * ‖z - L.adjoint v‖ ^ 2 : ℝ) : EReal) -
      ({}^[(1 : PosReal)] ι[K]) (z - L.adjoint v)) +
        (ψ∗[hψ] v : EReal) +
          ((⟪v, r⟫_ℝ : ℝ) : EReal)
local notation "ownerPrimalObj" =>
  fun x : H ↦
    (ι[K] x : EReal) + (ψ (L x - r) : EReal) +
      ((((1 / 2 : ℝ) * ‖x - z‖ ^ 2 : ℝ) : EReal))

include hψ hψ_ph in
/-- Helper for Example 19.8: positive homogeneity identifies `ψ` with the support function of its
subdifferential at the origin, and this subdifferential is nonempty, closed, and convex. -/
lemma supportFunction_subdifferential_zero_data_of_positivelyHomogeneous_mem_gammaZero :
    ψ.asEReal = σ[D] ∧ Set.Nonempty D ∧ IsClosed D ∧ Convex ℝ D := by
  -- Start from the Chapter 14 support-function description of the linear minorant set.
  obtain ⟨hsupport, hminorant_nonempty, hminorant_closed, hminorant_convex⟩ :=
    eq_supportFunction_linearMinorantSet_of_positivelyHomogeneous_mem_gammaZero hψ_ph hψ
  -- The support-function formula forces `ψ 0 = 0`, so the linear minorant set is `(∂ ψ) 0`.
  have hzero : (ψ 0 : EReal) = 0 :=
    value_zero_eq_zero_of_eq_supportFunction_nonempty hsupport hminorant_nonempty
  have hminorant_eq : linearMinorantSet ψ = D :=
    linearMinorantSet_eq_subdifferential_zero hzero
  -- Rewrite the Chapter 14 data into the Chapter 16 subdifferential-at-zero package.
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hminorant_eq] using hsupport
  · simpa [hminorant_eq] using hminorant_nonempty
  · simpa [hminorant_eq] using hminorant_closed
  · simpa [hminorant_eq] using hminorant_convex

include hψ_ph in
/-- Helper for Example 19.8: the Fenchel conjugate of `ψ` is the indicator of
`(∂ ψ) 0` when `ψ` is positively homogeneous and belongs to `Γ₀(G)`. -/
lemma gammaZeroConjugate_eq_indicator_subdifferential_zero_of_positivelyHomogeneous_mem_gammaZero :
    (fun v : G ↦ (ψ∗[hψ] v : EReal)) = (ι[D]).asEReal := by
  obtain ⟨hsupport, hD_nonempty, hD_closed, hD_convex⟩ :=
    supportFunction_subdifferential_zero_data_of_positivelyHomogeneous_mem_gammaZero
      (hψ := hψ) (hψ_ph := hψ_ph)
  -- Rewrite `ψ` as a support function and then use the biconjugate formula for closed convex
  -- indicators.
  funext v
  calc
    (ψ∗[hψ] v : EReal) = ψ.asEReal∗ v := by
      rw [gammaZeroConjugate_apply]
    _ = (σ[D])∗ v := by
      rw [hsupport]
    _ = ((ι[D]).asEReal)∗∗ v := by
      rw [← conjugate_indicator_eq_supportFunction D]
    _ = ((ι[D]).asEReal) v := by
      simpa using congrFun
        (biconjugate_indicator_eq_indicator_of_isClosed_convex D hD_closed hD_convex) v
    _ = (ι[D] v : EReal) := rfl

/-- Helper for Example 19.8: the unit Moreau envelope of the indicator of the polar cone is the
half squared distance to that polar cone. -/
lemma unit_moreauEnvelope_indicator_polarCone_eq_half_sq_infDist (x : H) :
    ({}^[(1 : PosReal)] ι[Kᵒ⊖]) x =
      ((((1 / 2 : ℝ) * Metric.infDist x (Kᵒ⊖) ^ 2 : ℝ) : EReal)) := by
  have hmoreau :=
    congrFun (indicator_moreauEnvelope_eq_scaled_sq_infEDist (Kᵒ⊖) (1 : PosReal)) x
  have hpolar_nonempty : (Kᵒ⊖ : Set H).Nonempty := by
    refine ⟨0, ?_⟩
    simpa using Set.zero_mem_polarCone K
  have hdist_top : (Metric.infEDist x (Kᵒ⊖) : EReal) ≠ ⊤ := by
    intro htop
    rcases hpolar_nonempty with ⟨y, hy⟩
    exact ne_top_of_le_ne_top (edist_ne_top x y) (Metric.infEDist_le_edist_of_mem hy)
      (by simpa using htop)
  have hsq :
      (Metric.infEDist x (Kᵒ⊖) : EReal) ^ 2 / (2 : EReal) =
        (((Metric.infDist x (Kᵒ⊖) ^ 2) / 2 : ℝ) : EReal) := by
    have hdist_ne_bot : (Metric.infEDist x (Kᵒ⊖) : EReal) ≠ ⊥ := by
      simp
    have htwo : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
    rw [pow_two, ← EReal.coe_toReal hdist_top hdist_ne_bot,
      ← EReal.coe_toReal hdist_top hdist_ne_bot, htwo, ← EReal.coe_mul, ← EReal.coe_div]
    simp [Metric.infDist, pow_two]
  calc
    ({}^[(1 : PosReal)] ι[Kᵒ⊖]) x
        = (Metric.infEDist x (Kᵒ⊖) : EReal) ^ 2 / (2 * ((1 : PosReal) : ℝ) : EReal) := hmoreau
    _ = (Metric.infEDist x (Kᵒ⊖) : EReal) ^ 2 / (2 : EReal) := by
      norm_num
    _ = (((Metric.infDist x (Kᵒ⊖) ^ 2) / 2 : ℝ) : EReal) := hsq
    _ = ((((1 / 2 : ℝ) * Metric.infDist x (Kᵒ⊖) ^ 2 : ℝ) : EReal)) := by
      congr 1
      ring

include hK_nonempty hK_cone hψ_ph in
/-- Helper for Example 19.8: after specializing Proposition 19.5 to `φ = ι[K]`, the owner dual
objective is the textbook dual objective plus the indicator of `(∂ ψ) 0`. -/
lemma specialized_dual_owner_eq_dualObj_add_indicator_subdifferential_zero
    (hindicator : ι[K] ∈ Γ₀(H)) :
    ownerDualObj = fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal) := by
  -- Instead of reconstructing Proposition 19.5's hidden perturbation object,
  -- move through the two public dual-objective bridge theorems that share that hidden left-hand
  -- side and then normalize the visible terms.
  funext v
  have hindicator_conj :
      ((ι[K])∗[hindicator]) = ι[Kᵒ⊖] := by
    -- Rewrite the packaged conjugate of `ι[K]` using the cone-indicator conjugacy from
    -- Example 13.3(ii).
    ext x
    change (((ι[K])∗[hindicator] x : EReal)) = (ι[Kᵒ⊖] x : EReal)
    calc
      (((ι[K])∗[hindicator] x : EReal)) = ((ι[K]).asEReal∗ x) := by
        rw [gammaZeroConjugate_apply]
      _ = (ι[Kᵒ⊖] x : EReal) := by
        simpa using congrFun
          (conjugate_indicator_eq_indicator_polarCone_of_nonempty_isCone
            K hK_nonempty hK_cone) x
  have hψ_conj : ψ∗[hψ] = ι[D] := by
    -- Positive homogeneity identifies the packaged conjugate of `ψ` with the indicator of
    -- `(∂ ψ) 0`.
    ext x
    change ((ψ∗[hψ] x : EReal)) = (ι[D] x : EReal)
    simpa using congrFun
      (gammaZeroConjugate_eq_indicator_subdifferential_zero_of_positivelyHomogeneous_mem_gammaZero
        (hψ := hψ) (hψ_ph := hψ_ph)) x
  -- Follow Proposition 19.5 from the owner quadratic-minus-Moreau surface to the textbook
  -- `(19.9)` surface, then rewrite the cone and positively homogeneous pieces.
  have howner_quad :=
    perturbationDualObjective_proximalComposite_eq_quadratic_sub_moreauEnvelope
      (φ := ι[K]) (hφ := hindicator) (hψ := hψ) (z := z) (r := r) (L := L) v
  have howner_trans :=
    congrFun
      (perturbationDualObjective_compositePerturbationFunction_proximalObjective_translate
        (φ := ι[K]) (hφ := hindicator) (hψ := hψ) (z := z) (r := r) (L := L)) v
  have hsub_eq :
      proximalCompositeDualObjective (ι[K]) ψ hψ z r L v - ((((‖z‖ ^ 2) / 2 : ℝ) : EReal)) =
        (({}^[(1 : PosReal)] ((ι[K])∗[hindicator])) (z - L.adjoint v) +
            (ψ∗[hψ] v : EReal) + ((⟪v, r⟫_ℝ : ℝ) : EReal)) -
          ((((‖z‖ ^ 2) / 2 : ℝ) : EReal)) :=
    howner_quad.symm.trans howner_trans
  have hcancel :
      ∀ {a b : EReal} {c : ℝ}, a - (c : EReal) = b - (c : EReal) → a = b := by
    intro a b c hab
    cases a with
    | bot =>
      cases b with
      | bot => rfl
      | top => simp at hab
      | coe r =>
        rw [EReal.bot_sub, ← EReal.coe_sub] at hab
        exact (EReal.bot_ne_coe _ hab).elim
    | top =>
      cases b with
      | bot => simp at hab
      | top => rfl
      | coe r =>
        rw [EReal.top_sub_coe, ← EReal.coe_sub] at hab
        exact (EReal.top_ne_coe _ hab).elim
    | coe r₁ =>
      cases b with
      | bot =>
        rw [EReal.bot_sub, ← EReal.coe_sub] at hab
        exact (EReal.coe_ne_bot _ hab).elim
      | top =>
        rw [EReal.top_sub_coe, ← EReal.coe_sub] at hab
        exact (EReal.coe_ne_top _ hab).elim
      | coe r₂ =>
        rw [← EReal.coe_sub, ← EReal.coe_sub] at hab
        exact congrArg (fun t : ℝ ↦ (t : EReal)) (sub_left_inj.mp (EReal.coe_eq_coe_iff.mp hab))
  have howner_eq :
      ownerDualObj v =
        ({}^[(1 : PosReal)] ((ι[K])∗[hindicator])) (z - L.adjoint v) +
          (ψ∗[hψ] v : EReal) + ((⟪v, r⟫_ℝ : ℝ) : EReal) :=
    hcancel hsub_eq
  calc
    ownerDualObj v =
        ({}^[(1 : PosReal)] ((ι[K])∗[hindicator])) (z - L.adjoint v) +
          (ψ∗[hψ] v : EReal) +
            ((⟪v, r⟫_ℝ : ℝ) : EReal) := howner_eq
    _ = ({}^[(1 : PosReal)] ι[Kᵒ⊖]) (z - L.adjoint v) +
          (ι[D] v : EReal) +
            ((⟪v, r⟫_ℝ : ℝ) : EReal) := by
      rw [hindicator_conj, hψ_conj]
    _ = ((((1 / 2 : ℝ) * Metric.infDist (z - L.adjoint v) (Kᵒ⊖) ^ 2 : ℝ) : EReal)) +
          (ι[D] v : EReal) +
            ((⟪v, r⟫_ℝ : ℝ) : EReal) := by
      rw [unit_moreauEnvelope_indicator_polarCone_eq_half_sq_infDist (K := K) (x := z - L.adjoint v)]
    _ = (dualObj v : EReal) + (ι[D] v : EReal) := by
      rw [EReal.coe_add]
      ac_rfl

include hK_nonempty hK_closed hK_convex hK_cone hψ hψ_ph hsri in
/-- Example 19.8 (1): let `D = (∂ ψ) 0`. If `K` is a nonempty closed convex cone,
`ψ ∈ Γ₀(G)` is positively homogeneous, and `r ∈ sri (L(K) - dom ψ)`, then the dual problem
`(19.14)`,
`min { (1 / 2) d_{Kᵒ⊖}(z - L^* v)^2 + ⟪v, r⟫ | v ∈ D }`,
has at least one solution. -/
theorem argminOn_dual_subdifferential_zero_nonempty_for_cone_positivelyHomogeneous_problem :
    (Argmin[D] dualObj).Nonempty := by
  have hindicator : ι[K] ∈ Γ₀(H) :=
    indicator_mem_gammaZero_of_nonempty_isClosed_convex hK_nonempty hK_closed hK_convex
  have hsri_owner : r ∈ sri (L '' effectiveDomain (ι[K]) - effectiveDomain ψ) := by
    -- The indicator domain is exactly `K`, so the owner's regularity condition is the given one.
    simpa [effectiveDomain_indicator] using hsri
  obtain ⟨howner_nonempty, _⟩ :=
    argmin_proximalCompositeDual_nonempty_and_argmin_primal_eq_singleton_proximityOperator
      (φ := ι[K]) (hφ := hindicator) (hψ := hψ) (z := z) (r := r) (L := L) hsri_owner
  obtain ⟨w, hw⟩ := howner_nonempty
  have hdual_rewrite :
      ownerDualObj = fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal) :=
    specialized_dual_owner_eq_dualObj_add_indicator_subdifferential_zero
      (K := K) (hK_nonempty := hK_nonempty) (hK_cone := hK_cone)
      (hψ := hψ) (hψ_ph := hψ_ph) (z := z) (r := r) (L := L) hindicator
  have hw_global :
      w ∈ Argmin (fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal)) := by
    -- Rewrite the owner argmin statement into the textbook global dual objective.
    rw [mem_argmin_iff] at hw ⊢
    change IsMinOn ownerDualObj Set.univ w at hw
    rwa [hdual_rewrite] at hw
  obtain ⟨_, hD_nonempty, _, _⟩ :=
    supportFunction_subdifferential_zero_data_of_positivelyHomogeneous_mem_gammaZero
      (hψ := hψ) (hψ_ph := hψ_ph)
  have hw_mem_D : w ∈ D := by
    -- Compare against a feasible point in `D`; outside `D` the indicator term makes the objective
    -- equal `⊤`, so a global minimizer cannot lie there.
    rw [mem_argmin_iff, isMinOn_univ_iff] at hw_global
    obtain ⟨d0, hd0⟩ := hD_nonempty
    by_contra hw_not_mem
    have hw_top :
        ((fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal)) w) = ⊤ := by
      have htop : (ι[D] w : EReal) = ⊤ := by simp [ERealFunction.indicator_apply, hw_not_mem]
      dsimp only
      rw [htop]
      exact EReal.coe_add_top _
    have hd0_not_top :
        ((fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal)) d0) ≠ ⊤ := by
      have h0 : (ι[D] d0 : EReal) = 0 := by simp [ERealFunction.indicator_apply, hd0]
      dsimp only
      rw [h0, add_zero]
      exact EReal.coe_ne_top _
    have hmin : ((fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal)) w) ≤
        ((fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal)) d0) :=
      hw_global d0
    rw [hw_top] at hmin
    exact hd0_not_top (top_le_iff.mp hmin)
  have hdual_not_bot : ∀ v ∉ D, (dualObj v : EReal) ≠ ⊥ := by
    -- The quadratic-distance-plus-linear term is real-valued, hence never `⊥`.
    intro v _
    exact EReal.coe_ne_bot _
  have hargminOn :
      Argmin[D] (fun v : G ↦ (dualObj v : EReal)) =
        D ∩ Argmin (fun v : G ↦ (dualObj v : EReal) + (ι[D] v : EReal)) :=
    argminOn_eq_inter_argmin_add_indicator (f := fun v : G ↦ (dualObj v : EReal)) D hdual_not_bot
  have hw_on :
      w ∈ Argmin[D] (fun v : G ↦ (dualObj v : EReal)) := by
    rw [hargminOn]
    exact ⟨hw_mem_D, hw_global⟩
  exact ⟨w, by simpa using hw_on⟩

include hK_cone hψ hψ_ph hsri in
/-- Example 19.8 (2): let `D = (∂ ψ) 0`. If `v` solves the dual problem `(19.14)`, then the
unique solution of the cone-constrained primal problem `(19.13)`,
`min { ψ(Lx - r) + (1 / 2) ‖x - z‖^2 | x ∈ K }`, is the metric projection of
`z - L^* v` onto `K`. -/
theorem
    argminOn_cone_positivelyHomogeneous_plus_half_sqDist_eq_singleton_projection_of_mem_dualArgmin
    {v : G} (hv : v ∈ Argmin[D] dualObj) :
    Argmin[K] primalObj = {P[K, hK_cheb] (z - L.adjoint v)} := by
  have hindicator : ι[K] ∈ Γ₀(H) :=
    indicator_mem_gammaZero_of_nonempty_isClosed_convex hK_nonempty hK_closed hK_convex
  have hsri_owner : r ∈ sri (L '' effectiveDomain (ι[K]) - effectiveDomain ψ) := by
    -- The indicator domain is `K`, so Proposition 19.5 applies with the same regularity input.
    simpa [effectiveDomain_indicator] using hsri
  have hdual_not_bot : ∀ u ∉ D, (dualObj u : EReal) ≠ ⊥ := by
    -- The dual objective is real-valued before the indicator is added.
    intro u _
    exact EReal.coe_ne_bot _
  have hdual_argminOn :
      Argmin[D] (fun u : G ↦ (dualObj u : EReal)) =
        D ∩ Argmin (fun u : G ↦ (dualObj u : EReal) + (ι[D] u : EReal)) :=
    argminOn_eq_inter_argmin_add_indicator (f := fun u : G ↦ (dualObj u : EReal)) D hdual_not_bot
  have hv_on : v ∈ Argmin[D] (fun u : G ↦ (dualObj u : EReal)) := by
    simpa using hv
  have hv_global :
      v ∈ Argmin (fun u : G ↦ (dualObj u : EReal) + (ι[D] u : EReal)) := by
    -- Drop the explicit constraint now that the indicator term encodes it.
    rw [hdual_argminOn] at hv_on
    exact hv_on.2
  have hdual_rewrite :
      ownerDualObj = fun u : G ↦ (dualObj u : EReal) + (ι[D] u : EReal) :=
    specialized_dual_owner_eq_dualObj_add_indicator_subdifferential_zero
      (K := K) (hK_nonempty := hK_nonempty) (hK_cone := hK_cone)
      (hψ := hψ) (hψ_ph := hψ_ph) (z := z) (r := r) (L := L) hindicator
  have hv_owner : v ∈ Argmin ownerDualObj := by
    -- Translate the textbook dual argmin back to the owner objective from Proposition 19.5.
    rw [mem_argmin_iff] at hv_global ⊢
    rwa [hdual_rewrite]
  obtain ⟨_, hprimal_singleton⟩ :=
    argmin_proximalCompositeDual_nonempty_and_argmin_primal_eq_singleton_proximityOperator
      (φ := ι[K]) (hφ := hindicator) (hψ := hψ) (z := z) (r := r) (L := L) hsri_owner
  have hprox :
      Prox[ι[K], hindicator] = P[K, hK_cheb] := by
    simpa using
      proximityOperator_indicator_eq_projectionPoint_of_nonempty_isClosed_convex
        hK_nonempty hK_closed hK_convex
  have howner_primal :
      Argmin (fun x : H ↦ primalObj x + (ι[K] x : EReal)) =
        ({P[K, hK_cheb] (z - L.adjoint v)} : Set H) := by
    -- Rewrite the owner's primal surface as the constrained objective plus the indicator of `K`.
    have hpfun :
        proximalCompositePrimalObjective (ι[K]) ψ z r L =
          fun x : H ↦ primalObj x + (ι[K] x : EReal) := by
      funext x
      dsimp only [proximalCompositePrimalObjective_apply]
      ac_rfl
    have hv_owner' : v ∈ Argmin (proximalCompositeDualObjective (ι[K]) ψ hψ z r L) := hv_owner
    have hs := hprimal_singleton hv_owner'
    rw [hpfun, hprox] at hs
    exact hs
  have hprimal_not_bot : ∀ x ∉ K, primalObj x ≠ ⊥ := by
    -- The penalty lies in `]-∞, +∞]`, and the quadratic term is finite.
    intro x _
    exact EReal.add_ne_bot_iff.mpr ⟨ne_of_gt (ψ (L x - r)).2, EReal.coe_ne_bot _⟩
  have hprimal_argminOn :
      Argmin[K] primalObj = K ∩ Argmin (fun x : H ↦ primalObj x + (ι[K] x : EReal)) :=
    argminOn_eq_inter_argmin_add_indicator (f := primalObj) K hprimal_not_bot
  -- Intersect the owner singleton with `K`; the projection point already belongs to `K`.
  rw [hprimal_argminOn, howner_primal]
  ext x
  constructor
  · intro hx
    exact hx.2
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨projectionPoint_mem K hK_cheb (z - L.adjoint v), Set.mem_singleton _⟩

end PrimalSolutionsViaDualSolutions

end ERealFunction
