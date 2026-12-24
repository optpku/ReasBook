/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_58
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Theorem_19_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap28.Problem_28_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Corollary_26_36

open Filter
open ContinuousLinearMap
open SetValuedOperator
open scoped BigOperators InnerProductSpace Pointwise SetValuedOperator Topology

universe u v

noncomputable section

namespace ERealFunction

section FiniteFamilyCompositePrimalDualAlgorithm

variable {I : Type v} {H : Type u} {K : I → Type u}
variable [Fintype I]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)]
variable [∀ i, CompleteSpace (K i)]

private def lpFamily
    (w : ∀ i, K i) : lp K 2 :=
  (lpPiLpₗᵢ K ℝ).symm (WithLp.toLp 2 w)

omit [∀ i, CompleteSpace (K i)] in
@[simp] private theorem lpFamily_apply
    (w : ∀ i, K i) (i : I) :
    lpFamily w i = w i := by
  change ((lpPiLpₗᵢ K ℝ).symm (WithLp.toLp 2 w)) i = w i
  rw [coe_lpPiLpₗᵢ_symm]

/-- The canonical product-space resolvent realizer for the subdifferential specialization of the
finite-family forward-backward-forward recursion from Proposition 28.21. -/
private def finiteFamilySubdifferentialForwardBackwardForwardResolvent
    {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H)) (z : H) (r : lp K 2)
    {g : ∀ i, K i → Set.Ioi (⊥ : EReal)} (hg : ∀ i, g i ∈ Γ₀(K i))
    (γ : PosReal) : H × lp K 2 → H × lp K 2 :=
  fun xv ↦
    ( Prox[γ, h, hh] (xv.1 + (γ : ℝ) • z)
    , lpFamily fun i ↦
        xv.2 i -
          (γ : ℝ) •
            (r i + Prox[(γ⁻¹ : PosReal), g i, hg i] (((γ : ℝ)⁻¹) • xv.2 i - r i)) )

omit [CompleteSpace H] in
/-- Helper for Proposition 28.21: the resolvent of `γ • ∂ f` is the scaled proximity operator. -/
private lemma mem_resolvent_smul_subdifferential_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(E))
    (γ : PosReal) (w p : E) :
    w - p ∈ ((γ : ℝ) • (∂ f : SetValuedOperator E E)) p ↔ p = Prox[γ, f, hf] w := by
  rw [← subdifferential_posReal_smul_eq_smul f γ]
  exact (eq_proximityOperator_iff_sub_mem_subdifferential (smul_mem_gammaZero f hf γ) w p).symm

/-- Helper for Proposition 28.21: the resolvent of the scaled Kuhn--Tucker operator is the explicit
product-space map built from proximity operators. -/
private lemma finiteFamilyResolvent_toSetValuedOperator_eq
    {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H)) (z : H) (r : lp K 2)
    {g : ∀ i, K i → Set.Ioi (⊥ : EReal)} (hg : ∀ i, g i ∈ Γ₀(K i)) (γ : PosReal) :
    (finiteFamilySubdifferentialForwardBackwardForwardResolvent hh z r hg γ).toSetValuedOperator =
      J[((γ : ℝ) •
        composite_kuhn_tucker_operator z (∂ h) r (familyOperator fun i ↦ ∂ (g i)))] := by
  funext ⟨x, v⟩
  have hprimal : J[((γ : ℝ) • (∂ h : SetValuedOperator H H))] (x + (γ : ℝ) • z) =
      {Prox[γ, h, hh] (x + (γ : ℝ) • z)} := by
    ext p
    rw [mem_resolvent_smul_iff_sub_mem_smul, Set.mem_singleton_iff]
    exact mem_resolvent_smul_subdifferential_iff hh γ _ p
  have hdual : J[(((γ : ℝ)⁻¹) • familyOperator fun i ↦ (∂ (g i) : SetValuedOperator (K i) (K i)))]
      (((γ : ℝ)⁻¹) • v - r) =
        {lpFamily fun i ↦ Prox[(γ⁻¹ : PosReal), g i, hg i] (((γ : ℝ)⁻¹) • v i - r i)} := by
    ext p
    refine (mem_resolvent_smul_iff_sub_mem_smul (familyOperator fun i ↦ ∂ (g i))
      (γ⁻¹ : PosReal) _ p).trans ?_
    rw [Set.mem_singleton_iff]
    -- Both sides are coordinatewise statements.
    have hcoord : ((γ : ℝ)⁻¹ • v - r - p ∈
        ((((γ⁻¹ : PosReal) : ℝ)) • familyOperator fun i ↦ (∂ (g i))) p) ↔
          ∀ i, (γ : ℝ)⁻¹ • v i - r i - p i ∈ ((((γ⁻¹ : PosReal) : ℝ)) • (∂ (g i))) (p i) := by
      constructor
      · rintro ⟨u, hu, hup⟩ i
        exact ⟨u i, hu i, congrArg (fun w : lp K 2 ↦ w i) hup⟩
      · intro hall
        choose u hu hup using hall
        refine ⟨lpFamily u, fun i ↦ ?_, ?_⟩
        · rw [lpFamily_apply]
          exact hu i
        · ext i
          change ((γ⁻¹ : PosReal) : ℝ) • lpFamily u i = _
          rw [lpFamily_apply]
          exact hup i
    refine hcoord.trans ⟨fun hall ↦ ?_, fun hp i ↦ ?_⟩
    · ext i
      rw [lpFamily_apply]
      exact (mem_resolvent_smul_subdifferential_iff (hg i) (γ⁻¹ : PosReal) _ _).1 (hall i)
    · refine (mem_resolvent_smul_subdifferential_iff (hg i) (γ⁻¹ : PosReal) _ _).2 ?_
      rw [hp, lpFamily_apply]
  rw [Function.toSetValuedOperator_apply, resolvent_composite_kuhn_tucker_operator_eq, hprimal,
    hdual, Set.singleton_add_singleton, Set.smul_set_singleton, Set.singleton_sub_singleton,
    Set.singleton_prod_singleton]
  rfl

omit [CompleteSpace H] in
/-- Helper for Proposition 28.21: the tilted function `h - ⟪·, z⟫` belongs to `Γ₀(H)`. -/
private lemma linearTilt_mem_gammaZero
    {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H)) (z : H) : linearTilt z h ∈ Γ₀(H) := by
  have hlin : (fun x : H ↦ -⟪x, z⟫_ℝ).toEReal ∈ Γ₀(H) :=
    real_toEReal_mem_gammaZero_of_continuous_convexOn_univ _
      (continuous_id.inner continuous_const).neg
      ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq (by
        simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
        ring)⟩
  have heq : linearTilt z h = h + (fun x : H ↦ -⟪x, z⟫_ℝ).toEReal := by
    funext x
    apply Subtype.ext
    change (h x : EReal) - ((⟪x, z⟫_ℝ : ℝ) : EReal) = (h x : EReal) + ((-⟪x, z⟫_ℝ : ℝ) : EReal)
    rw [EReal.coe_neg, sub_eq_add_neg]
  obtain ⟨x, hx⟩ := (mem_gammaZero_iff.1 hh).2.nonempty
  rw [heq]
  exact pointwiseAdd_mem_gammaZero h _ hh hlin
    ⟨x, hx, by rw [Function.effectiveDomain_toEReal]; exact Set.mem_univ x⟩

/-- Helper for Proposition 28.21: the shifted Hilbert sum of the functions `g i` belongs to
`Γ₀`. -/
private lemma shiftedHilbertSum_mem_gammaZero (r : lp K 2)
    {g : ∀ i, K i → Set.Ioi (⊥ : EReal)} (hg : ∀ i, g i ∈ Γ₀(K i)) :
    shiftedHilbertSum r g ∈ Γ₀(lp K 2) := by
  have heq : shiftedHilbertSum r g = directSumFunction (fun i yi ↦ g i (yi - r i)) := by
    funext y
    exact Subtype.ext (congrFun (shiftedHilbertSum_asEReal_eq_directSumFunction_shifted r g) y)
  rw [heq]
  exact directSumFunction_mem_gammaZero_of_forall_mem_gammaZero _ fun i ↦
    by simpa only [neg_add_eq_sub] using translate_left_mem_gammaZero (hg i) (-(r i))

omit [CompleteSpace H] in
/-- Helper for Proposition 28.21: the Kuhn--Tucker relation for `h` is a subgradient relation for
the tilted function. -/
private lemma neg_adjoint_mem_subdifferential_linearTilt
    {h : H → Set.Ioi (⊥ : EReal)} {z x s : H} (hs : z - s ∈ (∂ h) x) :
    -s ∈ (∂ (linearTilt z h)) x := by
  rw [mem_subdifferential_iff] at hs ⊢
  intro y
  have h0 : ((⟪y - x, z - s⟫_ℝ : ℝ) : EReal) + (h x : EReal) ≤ (h y : EReal) := hs y
  have h1 := EReal.sub_le_sub h0 (le_refl ((⟪y, z⟫_ℝ : ℝ) : EReal))
  refine le_trans (le_of_eq ?_) h1
  change ((⟪y - x, -s⟫_ℝ : ℝ) : EReal) + ((h x : EReal) - ((⟪x, z⟫_ℝ : ℝ) : EReal)) = _
  have hreal : ⟪y - x, -s⟫_ℝ = ⟪y - x, z - s⟫_ℝ - ⟪y, z⟫_ℝ + ⟪x, z⟫_ℝ := by
    rw [inner_neg_right, inner_sub_right, inner_sub_left y x z]
    ring
  rw [hreal]
  have hbot : (h x : EReal) ≠ ⊥ := (h x).2.ne'
  induction hval : (h x : EReal) with
  | bot => exact absurd hval hbot
  | top => rw [EReal.top_sub_coe, EReal.coe_add_top, EReal.coe_add_top, EReal.top_sub_coe]
  | coe t =>
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    ring

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)] in
/-- Helper for Proposition 28.21: the coercion from `ℝ` to `EReal` commutes with finite sums. -/
private lemma ereal_coe_sum (a : I → ℝ) : ((∑ i, a i : ℝ) : EReal) = ∑ i, (a i : EReal) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, EReal.coe_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

omit [∀ i, CompleteSpace (K i)] in
/-- Helper for Proposition 28.21: the coordinatewise Kuhn--Tucker relations for `g i` form a
subgradient relation for the shifted Hilbert sum. -/
private lemma mem_subdifferential_shiftedHilbertSum (r : lp K 2)
    {g : ∀ i, K i → Set.Ioi (⊥ : EReal)} {w v : lp K 2}
    (hv : ∀ i, v i ∈ (∂ (g i)) (w i - r i)) :
    v ∈ (∂ (shiftedHilbertSum r g)) w := by
  rw [mem_subdifferential_iff]
  intro y
  change ((⟪y - w, v⟫_ℝ : ℝ) : EReal) + (shiftedHilbertSum r g w : EReal) ≤
    (shiftedHilbertSum r g y : EReal)
  rw [shiftedHilbertSum_apply_eq_sum_of_fintype, shiftedHilbertSum_apply_eq_sum_of_fintype,
    lp.inner_eq_tsum, tsum_fintype, ereal_coe_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := mem_subdifferential_iff _ _ _ |>.1 (hv i) (y i - r i)
  rw [sub_sub_sub_cancel_right] at hi
  exact hi

/-- Proposition 28.21 (1): under the source range assumption `(28.76)` and the recursion
`(28.77)`, the primal residuals `x_n - p_{1,n}` of the canonical Chapter 26 finite-family
forward-backward-forward specialization converge strongly to `0`. -/
theorem finite_family_subdifferential_forward_backward_forward_primal_residual_tendsto_zero
    {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H)) (z : H) (r : lp K 2)
    {g : ∀ i, K i → Set.Ioi (⊥ : EReal)} (hg : ∀ i, g i ∈ Γ₀(K i))
    (L : ∀ i, H →L[ℝ] K i)
    (hz :
      z ∈ SetValuedOperator.range
        ((∂ h) +
          (ContinuousLinearMap.toLpOperator L).adjointImage
            ((SetValuedOperator.familyOperator fun i ↦ ∂ (g i)).translate r)))
    (γ : PosReal)
    (hγ_lt : (γ : ℝ) < (1 : ℝ) / Real.sqrt (∑ i, ‖L i‖ ^ 2))
    (x0 : H) (v0 : lp K 2) :
    let JγM :=
      finiteFamilySubdifferentialForwardBackwardForwardResolvent hh z r hg γ
    let x :=
      compositeForwardBackwardForwardPrimalIteration
        z (∂ h) r (familyOperator fun i ↦ ∂ (g i)) (toLpOperator L) γ JγM x0 v0
    let p1 :=
      compositeForwardBackwardForwardPrimalResolventSequence
        z (∂ h) r (familyOperator fun i ↦ ∂ (g i)) (toLpOperator L) γ JγM x0 v0
    Tendsto (fun n ↦ x n - p1 n) atTop (𝓝 (0 : H)) :=
  finite_family_compositeForwardBackwardForward_primalResidual_tendsto_zero z (∂ h) r
    (fun i ↦ ∂ (g i)) L (subdifferential_isMaximallyMonotone_of_mem_gammaZero hh)
    (fun i ↦ subdifferential_isMaximallyMonotone_of_mem_gammaZero (hg i)) hz γ hγ_lt _
    (finiteFamilyResolvent_toSetValuedOperator_eq hh z r hg γ) x0 v0

/-- Proposition 28.21 (2): under the source range assumption `(28.76)` and the recursion
`(28.77)`, every dual residual `v_{i,n} - p_{2,i,n}` of the canonical Chapter 26 finite-family
forward-backward-forward specialization converges strongly to `0`. -/
theorem finite_family_subdifferential_forward_backward_forward_dual_residual_tendsto_zero
    {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H)) (z : H) (r : lp K 2)
    {g : ∀ i, K i → Set.Ioi (⊥ : EReal)} (hg : ∀ i, g i ∈ Γ₀(K i))
    (L : ∀ i, H →L[ℝ] K i)
    (hz :
      z ∈ SetValuedOperator.range
        ((∂ h) +
          (ContinuousLinearMap.toLpOperator L).adjointImage
            ((SetValuedOperator.familyOperator fun i ↦ ∂ (g i)).translate r)))
    (γ : PosReal)
    (hγ_lt : (γ : ℝ) < (1 : ℝ) / Real.sqrt (∑ i, ‖L i‖ ^ 2))
    (x0 : H) (v0 : lp K 2) :
    let JγM :=
      finiteFamilySubdifferentialForwardBackwardForwardResolvent hh z r hg γ
    let v :=
      compositeForwardBackwardForwardDualIteration
        z (∂ h) r (familyOperator fun i ↦ ∂ (g i)) (toLpOperator L) γ JγM x0 v0
    let p2 :=
      compositeForwardBackwardForwardDualResolventSequence
        z (∂ h) r (familyOperator fun i ↦ ∂ (g i)) (toLpOperator L) γ JγM x0 v0
    ∀ i : I, Tendsto (fun n ↦ v n i - p2 n i) atTop (𝓝 (0 : K i)) :=
  finite_family_compositeForwardBackwardForward_dualResidual_tendsto_zero z (∂ h) r
    (fun i ↦ ∂ (g i)) L (subdifferential_isMaximallyMonotone_of_mem_gammaZero hh)
    (fun i ↦ subdifferential_isMaximallyMonotone_of_mem_gammaZero (hg i)) hz γ hγ_lt _
    (finiteFamilyResolvent_toSetValuedOperator_eq hh z r hg γ) x0 v0

/-- Proposition 28.21 (3): under the source range assumption `(28.76)` and the recursion
`(28.77)`, there exist primal and dual solutions of the Problem 28.20 objectives, represented by
the canonical Chapter 15/19 objective owners, whose subdifferential relations match the source
and to which the canonical Chapter 26 primal and dual iterates converge weakly. -/
theorem finite_family_subdifferential_forward_backward_forward_exists_primal_dual_weak_limits
    {h : H → Set.Ioi (⊥ : EReal)} (hh : h ∈ Γ₀(H)) (z : H) (r : lp K 2)
    {g : ∀ i, K i → Set.Ioi (⊥ : EReal)} (hg : ∀ i, g i ∈ Γ₀(K i))
    (L : ∀ i, H →L[ℝ] K i)
    (hz :
      z ∈ SetValuedOperator.range
        ((∂ h) +
          (ContinuousLinearMap.toLpOperator L).adjointImage
            ((SetValuedOperator.familyOperator fun i ↦ ∂ (g i)).translate r)))
    (γ : PosReal)
    (hγ_lt : (γ : ℝ) < (1 : ℝ) / Real.sqrt (∑ i, ‖L i‖ ^ 2))
    (x0 : H) (v0 : lp K 2) :
    let JγM :=
      finiteFamilySubdifferentialForwardBackwardForwardResolvent hh z r hg γ
    let x :=
      compositeForwardBackwardForwardPrimalIteration
        z (∂ h) r (familyOperator fun i ↦ ∂ (g i)) (toLpOperator L) γ JγM x0 v0
    let v :=
      compositeForwardBackwardForwardDualIteration
        z (∂ h) r (familyOperator fun i ↦ ∂ (g i)) (toLpOperator L) γ JγM x0 v0
    let primalObj :=
      compositePrimalObjective (linearTilt z h) (shiftedHilbertSum r g) (toLpOperator L)
    let dualObj :=
      compositeDualObjective (linearTilt z h) (shiftedHilbertSum r g) (toLpOperator L)
    ∃ xbar : H, ∃ vbar : lp K 2,
      xbar ∈ Argmin primalObj ∧
        vbar ∈ Argmin dualObj ∧
        z - ∑ i, (L i).adjoint (vbar i) ∈ (∂ h) xbar ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop
          (𝓝 (toWeakSpace ℝ H xbar)) ∧
        (∀ i : I, L i xbar - r i ∈ (∂ ((g i)∗[hg i])) (vbar i)) ∧
        ∀ i : I,
          Tendsto (fun n ↦ toWeakSpace ℝ (K i) (v n i)) atTop
            (𝓝 (toWeakSpace ℝ (K i) (vbar i))) := by
  obtain ⟨xbar, vbar, -, -, hx, hxlim, hv, hvlim⟩ :=
    finite_family_compositeForwardBackwardForward_exists_weakLimit_solution z (∂ h) r
      (fun i ↦ ∂ (g i)) L (subdifferential_isMaximallyMonotone_of_mem_gammaZero hh)
      (fun i ↦ subdifferential_isMaximallyMonotone_of_mem_gammaZero (hg i)) hz γ hγ_lt _
      (finiteFamilyResolvent_toSetValuedOperator_eq hh z r hg γ) x0 v0
  -- The Kuhn--Tucker relations characterize primal and dual solutions by Theorem 19.1.
  have hpair : -(toLpOperator L).adjoint vbar ∈ (∂ (linearTilt z h)) xbar ∧
      vbar ∈ (∂ (shiftedHilbertSum r g)) (toLpOperator L xbar) := by
    refine ⟨neg_adjoint_mem_subdifferential_linearTilt ?_,
      mem_subdifferential_shiftedHilbertSum r fun i ↦ ?_⟩
    · rwa [toLpOperator_adjoint_apply_eq_sum]
    · rw [toLpOperator_apply]
      exact hv i
  obtain ⟨hprimal, hdual, -⟩ := ((primal_dual_solution_tfae_for_composite_objective
    (linearTilt_mem_gammaZero hh z) (shiftedHilbertSum_mem_gammaZero r hg)
    (toLpOperator L) xbar vbar).out 1 0).1 hpair
  exact ⟨xbar, vbar, hprimal, hdual, hx, hxlim, fun i ↦
    (mem_subdifferential_iff_mem_subdifferential_gammaZeroConjugate (g i) (hg i) _ _).1 (hv i),
    hvlim⟩

end FiniteFamilyCompositePrimalDualAlgorithm

end ERealFunction
