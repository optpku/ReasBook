/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_37
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Fact_2_35
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Lemma_2_46
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_39.SelectionContinuity
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Proposition_18_10

open Filter
open SetValuedOperator
open scoped Gradient InnerProductSpace Topology

universe u

namespace ERealFunction

section DifferentiabilityAndStrictConvexity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → Set.Ioi (⊥ : EReal)}

/-- Helper for Corollary 18.11: if the subdifferential at `x` is the singleton `{u}`, then any
selection evaluated along a domain sequence converging to `x` converges weakly to `u`. -/
private lemma selection_values_tendsto_weak_of_subdifferential_eq_singleton
    (hf : f ∈ Γ₀(H)) {x u : H}
    (hx : x ∈ interior (effectiveDomain f))
    (hsubx : (∂ f) x = ({u} : Set H))
    (G : Selection (∂ f)) (z : ℕ → (∂ f).dom)
    (hz :
      Tendsto z atTop
        (𝓝 ⟨x, mem_subdifferentialDomain_of_mem_interior_effectiveDomain hf hx⟩)) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (G (z n) : H)) atTop (𝓝 (toWeakSpace ℝ H u)) := by
  let x0 : (∂ f).dom := ⟨x, mem_subdifferentialDomain_of_mem_interior_effectiveDomain hf hx⟩
  obtain ⟨ρ, hρpos, hρbounded⟩ :=
    subdifferential_ball_union_bounded_of_continuousPoint
      (f := f) hf.2
      (continuousPoint_of_mem_interior_effectiveDomain_of_mem_gammaZero hf hx)
  have hz_base : Tendsto (fun n ↦ (z n : H)) atTop (𝓝 x) :=
    (continuous_subtype_val.tendsto x0).comp hz
  have htail :
      ∀ᶠ n in atTop, (z n : H) ∈ Metric.ball x ρ := by
    exact hz_base.eventually (Metric.ball_mem_nhds x hρpos)
  rcases eventually_atTop.mp htail with ⟨N, hN⟩
  let s0 : Set H := (fun n ↦ (G (z n) : H)) '' {n : ℕ | n < N}
  have hs0_finite : s0.Finite := by
    classical
    simpa [s0] using (Set.finite_lt_nat N).image (fun n ↦ (G (z n) : H))
  have hrange_subset :
      Set.range (fun n ↦ (G (z n) : H)) ⊆ s0 ∪ ⋃ y ∈ Metric.ball x ρ, (∂ f) y := by
    rintro v ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr <| Set.mem_iUnion.2 ⟨(z n : H),
        Set.mem_iUnion.2 ⟨hN n (Nat.le_of_not_lt hn), selection_apply_mem G (z n)⟩⟩
  have hbounded :
      Bornology.IsBounded (Set.range fun n ↦ (G (z n) : H)) := by
    exact (hs0_finite.isBounded.union hρbounded).subset hrange_subset
  have hcluster_eq :
      ∀ w : H,
        IsSequentialClusterPt (fun n ↦ toWeakSpace ℝ H (G (z n) : H))
          (toWeakSpace ℝ H w) →
        w = u := by
    intro w hw
    rcases hw.exists_subseq_tendsto with ⟨φ, hφ, hφw⟩
    have hzφ :
        Tendsto (fun n ↦ z (φ n)) atTop (𝓝 x0) :=
      hz.comp hφ.tendsto_atTop
    have hzφ_base :
        Tendsto (fun n ↦ ((z (φ n)) : H)) atTop (𝓝 x) :=
      (continuous_subtype_val.tendsto x0).comp hzφ
    have hboundedSubseq :
        Bornology.IsBounded (Set.range fun n ↦ (G (z (φ n)) : H)) := by
      refine hbounded.subset ?_
      rintro v ⟨n, rfl⟩
      exact ⟨φ n, rfl⟩
    have hwmem : w ∈ (∂ f) x := by
      refine
        mem_subdifferential_of_tendsto_of_tendsto_toWeakSpace
          hf hzφ_base hφw hboundedSubseq ?_
      intro n
      exact selection_apply_mem G (z (φ n))
    have hw_single : w ∈ ({u} : Set H) := by
      rw [← hsubx]
      exact hwmem
    simpa using hw_single
  rcases
      (weaklyConvergent_iff_bounded_and_atMostOne_weakSequentialClusterPoint
        (fun n ↦ (G (z n) : H))).2
        ⟨hbounded, fun y w hy hw ↦ by
          calc
            y = u := hcluster_eq y hy
            _ = w := (hcluster_eq w hw).symm⟩ with
    ⟨w, hw⟩
  have hw_cluster :
      IsSequentialClusterPt (fun n ↦ toWeakSpace ℝ H (G (z n) : H))
        (toWeakSpace ℝ H w) := by
    exact ⟨id, strictMono_id, by simpa using hw⟩
  have hw_eq : w = u := hcluster_eq w hw_cluster
  simpa [hw_eq] using hw

/-- Helper for Corollary 18.11: a weakly continuous selection at an interior effective-domain
point yields the Gâteaux derivative given by the selected subgradient at that point. -/
private lemma hasGateauxDerivativeAt_of_selection_strongToWeakContinuousAt
    (hf : f ∈ Γ₀(H)) {x : H}
    (hx : x ∈ interior (effectiveDomain f))
    (G : Selection (∂ f))
    (hG :
      SelectionContinuousAt (∂ f) (fun z : (∂ f).dom ↦ toWeakSpace ℝ H (G z : H)) x) :
    HasGateauxDerivativeAt (fun y ↦ (f y : EReal).toReal)
      (InnerProductSpace.toDualMap ℝ H
        (G ⟨x, mem_subdifferentialDomain_of_mem_interior_effectiveDomain hf hx⟩ : H)) x := by
  let x0 : (∂ f).dom := ⟨x, mem_subdifferentialDomain_of_mem_interior_effectiveDomain hf hx⟩
  refine
    (hasGateauxDerivativeWithinAt_iff_tendsto_directionalDifferenceQuotient
      (C := Set.univ) (T := fun y ↦ (f y : EReal).toReal)
      (A := InnerProductSpace.toDualMap ℝ H (G x0 : H)) (x := x)).2 ?_
  refine ⟨hasRadialSegmentsAt_univ x, ?_⟩
  intro y
  rcases small_segment_subset_subdifferentialDom hf hx y with ⟨α0, hα0pos, hα0mem⟩
  let γ : ℝ → (∂ f).dom := fun α ↦
    if hα : α ∈ Set.Icc (0 : ℝ) α0 then
      ⟨x + α • y, hα0mem α hα⟩
    else
      x0
  have hγ_vals :
      (fun α ↦ (γ α : H)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] fun α : ℝ ↦ x + α • y := by
    have hIcc :
        ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ∈ Set.Icc (0 : ℝ) α0 := by
      have hlt :
          ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), α < α0 := by
        exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hα0pos)
      filter_upwards [self_mem_nhdsWithin, hlt] with α hαpos hαlt
      exact ⟨le_of_lt hαpos, hαlt.le⟩
    filter_upwards [hIcc] with α hα
    have hα' : 0 ≤ α ∧ α ≤ α0 := by
      simpa [Set.mem_Icc] using hα
    simp [γ, hα']
  have hγ_tendsto :
      Tendsto γ (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 x0) := by
    apply tendsto_subtype_rng.2
    have hline_cont : Continuous fun α : ℝ ↦ x + α • y := by
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hline0 : Tendsto (fun α : ℝ ↦ x + α • y) (𝓝 (0 : ℝ)) (𝓝 x) := by
      simpa using (hline_cont.continuousAt : ContinuousAt (fun α : ℝ ↦ x + α • y) 0).tendsto
    have hline :
        Tendsto (fun α : ℝ ↦ x + α • y) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 x) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds hline0
    exact Filter.Tendsto.congr' hγ_vals.symm hline
  have hupper_tendsto :
      Tendsto (fun α : ℝ ↦ inner ℝ (G (γ α) : H) y)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (inner ℝ (G x0 : H) y)) := by
    -- Weak continuity of the selection is only used through the continuous scalar coordinate.
    exact
      ((weakSpace_continuous_inner_right (H := H) y).tendsto (toWeakSpace ℝ H (G x0 : H))).comp
        ((hG x0.2).tendsto.comp hγ_tendsto)
  have hlower :
      ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        inner ℝ y (G x0 : H) ≤
          (((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) / α : ℝ) := by
    have hIcc :
        ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ∈ Set.Icc (0 : ℝ) α0 := by
      have hlt :
          ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), α < α0 := by
        exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hα0pos)
      filter_upwards [self_mem_nhdsWithin, hlt] with α hαpos hαlt
      exact ⟨le_of_lt hαpos, hαlt.le⟩
    filter_upwards [self_mem_nhdsWithin, hIcc] with α hαpos hα
    have hxeff :
        x ∈ effectiveDomain f :=
      subdifferentialDomain_subset_effectiveDomain_of_mem_gammaZero hf x0.2
    have hαeff :
        x + α • y ∈ effectiveDomain f :=
      subdifferentialDomain_subset_effectiveDomain_of_mem_gammaZero hf (hα0mem α hα)
    have hsub :
        inner ℝ ((x + α • y) - x) (G x0 : H) ≤
          (f (x + α • y) : EReal).toReal - (f x : EReal).toReal := by
      exact
        (ereal_affine_ineq_iff_inner_le_toReal_sub hxeff hαeff).1
          ((mem_subdifferential_iff (f := f) (x := x) (u := (G x0 : H))).1
            (selection_apply_mem G x0) (x + α • y))
    have hscaled :
        α * inner ℝ y (G x0 : H) ≤
          (f (x + α • y) : EReal).toReal - (f x : EReal).toReal := by
      simpa [sub_eq_add_neg, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc,
        inner_add_left, inner_smul_left, inner_sub_left] using hsub
    exact (le_div_iff₀ hαpos).2 (by simpa [mul_comm] using hscaled)
  have hupper :
      ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) / α : ℝ) ≤
          inner ℝ (G (γ α) : H) y := by
    have hIcc :
        ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ∈ Set.Icc (0 : ℝ) α0 := by
      have hlt :
          ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), α < α0 := by
        exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hα0pos)
      filter_upwards [self_mem_nhdsWithin, hlt] with α hαpos hαlt
      exact ⟨le_of_lt hαpos, hαlt.le⟩
    filter_upwards [self_mem_nhdsWithin, hIcc] with α hαpos hα
    have hxeff :
        x ∈ effectiveDomain f :=
      subdifferentialDomain_subset_effectiveDomain_of_mem_gammaZero hf x0.2
    have hγα :
        γ α = ⟨x + α • y, hα0mem α hα⟩ := by
      have hα' : 0 ≤ α ∧ α ≤ α0 := by
        simpa [Set.mem_Icc] using hα
      apply Subtype.ext
      simp [γ, hα']
    have hαeff :
        x + α • y ∈ effectiveDomain f :=
      subdifferentialDomain_subset_effectiveDomain_of_mem_gammaZero hf (hα0mem α hα)
    have hsub :
        inner ℝ (x - (x + α • y)) (G (γ α) : H) ≤
          (f x : EReal).toReal - (f (x + α • y) : EReal).toReal := by
      exact
        (ereal_affine_ineq_iff_inner_le_toReal_sub hαeff hxeff).1
          ((mem_subdifferential_iff (f := f) (x := x + α • y) (u := (G (γ α) : H))).1
            (by simpa [hγα] using selection_apply_mem G (γ α)) x)
    have hscaled :
        (f (x + α • y) : EReal).toReal - (f x : EReal).toReal ≤
          α * inner ℝ (G (γ α) : H) y := by
      have hsub' :
          -(α * inner ℝ (G (γ α) : H) y) ≤
            (f x : EReal).toReal - (f (x + α • y) : EReal).toReal := by
        simpa [real_inner_comm, sub_eq_add_neg, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc,
          inner_add_left, inner_smul_left, inner_sub_left] using hsub
      linarith
    exact (div_le_iff₀ hαpos).2 (by simpa [mul_comm] using hscaled)
  -- The quotient is squeezed between the fixed subgradient at `x` and the nearby selected
  -- subgradients, whose scalar coordinates converge back to the same limit.
  have hlower' :
      ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ((InnerProductSpace.toDualMap ℝ H (G x0 : H)) y) ≤
          (1 / α) • ((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) := by
    simpa [InnerProductSpace.toDualMap_apply_apply, real_inner_comm, div_eq_mul_inv, smul_eq_mul,
      mul_comm, mul_left_comm, mul_assoc] using hlower
  have hupper' :
      ∀ᶠ α : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (1 / α) • ((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) ≤
          inner ℝ (G (γ α) : H) y := by
    simpa [div_eq_mul_inv, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hupper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper_tendsto hlower' hupper'

/-- Helper for Corollary 18.11: the subdifferential domain of the Fenchel conjugate `f*`,
represented by `f∗[hf]`, is the range of the subdifferential of `f`. -/
lemma subdifferential_dom_gamma_zero_conjugate_eq_range_subdifferential
    (hf : f ∈ Γ₀(H)) :
    SetValuedOperator.dom (∂ (f∗[hf])) = SetValuedOperator.range (∂ f) := by
  -- Transport the conjugate subdifferential back to the inverse subdifferential of `f`.
  rw [← inverse_subdifferential_eq_subdifferential_gammaZeroConjugate (f := f) hf]
  -- The domain of an inverse set-valued operator is the range of the original operator.
  ext u
  constructor
  · intro hu
    rcases (SetValuedOperator.mem_dom_iff ((∂ f).inverse) u).1 hu with ⟨x, hx⟩
    exact (SetValuedOperator.mem_range_iff (∂ f) u).2 ⟨x, by
      simpa [SetValuedOperator.mem_inverse_iff] using hx⟩
  · intro hu
    rcases (SetValuedOperator.mem_range_iff (∂ f) u).1 hu with ⟨x, hx⟩
    exact (SetValuedOperator.mem_dom_iff ((∂ f).inverse) u).2 ⟨x, by
      simpa [SetValuedOperator.mem_inverse_iff] using hx⟩

/-- Helper for Corollary 18.11: pointwise Gâteaux differentiability on
`interior (effectiveDomain f)` can be packaged into a single gradient field. -/
lemma exists_gateaux_gradient_field_on_interior_of_gateaux_differentiable_on
    (hdiff :
      GateauxDifferentiableOn
        (fun x ↦ (f x : EReal).toReal)
        (interior (effectiveDomain f))) :
    ∃ gradf : H → H,
      HasGateauxDerivativeOn
        (fun x ↦ (f x : EReal).toReal)
        (fun x ↦ InnerProductSpace.toDualMap ℝ H (gradf x))
        (interior (effectiveDomain f)) := by
  classical
  let gradf : H → H := fun x ↦
    if hx : x ∈ interior (effectiveDomain f) then
      (InnerProductSpace.toDual ℝ H).symm (Classical.choose (hdiff x hx))
    else
      0
  refine ⟨gradf, ?_⟩
  intro x hx
  have hgrad_eq :
      InnerProductSpace.toDualMap ℝ H (gradf x) = Classical.choose (hdiff x hx) := by
    -- On the interior branch, the chosen vector represents the chosen derivative functional.
    change (InnerProductSpace.toDual ℝ H) (gradf x) = Classical.choose (hdiff x hx)
    simp [gradf, hx]
  -- Rewriting through the Riesz representation turns the pointwise derivative into the field form.
  simpa [hgrad_eq] using Classical.choose_spec (hdiff x hx)

/-- Helper for Corollary 18.11: the source identity `(18.31)` rewrites the conjugate
subdifferential domain as the image of any Gâteaux gradient field on
`interior (effectiveDomain f)`. -/
lemma subdifferential_dom_gamma_zero_conjugate_eq_gradient_image_of_hasGateauxDerivativeOn
    (hf : f ∈ Γ₀(H))
    (hdom : SetValuedOperator.dom (∂ f) = interior (effectiveDomain f))
    {gradf : H → H}
    (hgrad :
      HasGateauxDerivativeOn
        (fun x ↦ (f x : EReal).toReal)
        (fun x ↦ InnerProductSpace.toDualMap ℝ H (gradf x))
        (interior (effectiveDomain f))) :
    SetValuedOperator.dom (∂ (f∗[hf])) = gradf '' interior (effectiveDomain f) := by
  -- The source proof first identifies `dom (∂ f*)` with `ran (∂ f)`.
  rw [subdifferential_dom_gamma_zero_conjugate_eq_range_subdifferential (f := f) hf]
  -- Proposition 18.10 then turns that range into the gradient image under the domain hypothesis.
  simpa using
    (range_subdifferential_eq_gradientImage_of_hasGateauxDerivativeOn
      (f := f) (gradf := gradf) hf hdom hgrad)

/-- Helper for Corollary 18.11: under `dom (∂ f) = interior (effectiveDomain f)`, Gâteaux
differentiability on `interior (effectiveDomain f)` yields the source identity
`dom (∂ (f∗[hf])) = gradf '' interior (effectiveDomain f)`. -/
lemma exists_gateaux_gradient_field_with_subdifferential_dom_gamma_zero_conjugate_eq_image
    (hf : f ∈ Γ₀(H))
    (hdom : SetValuedOperator.dom (∂ f) = interior (effectiveDomain f))
    (hdiff :
      GateauxDifferentiableOn
        (fun x ↦ (f x : EReal).toReal)
        (interior (effectiveDomain f))) :
    ∃ gradf : H → H,
      HasGateauxDerivativeOn
        (fun x ↦ (f x : EReal).toReal)
        (fun x ↦ InnerProductSpace.toDualMap ℝ H (gradf x))
        (interior (effectiveDomain f)) ∧
      SetValuedOperator.dom (∂ (f∗[hf])) = gradf '' interior (effectiveDomain f) := by
  rcases
      exists_gateaux_gradient_field_on_interior_of_gateaux_differentiable_on
        (f := f) hdiff with
    ⟨gradf, hgrad⟩
  refine ⟨gradf, hgrad, ?_⟩
  -- Equation `(18.31)` is now exactly the direct source-facing helper.
  exact
    subdifferential_dom_gamma_zero_conjugate_eq_gradient_image_of_hasGateauxDerivativeOn
      (f := f) hf hdom hgrad

/-- Corollary 18.11. Let `f ∈ Γ₀(H)` satisfy `dom (∂ f) = interior (effectiveDomain f)`.
Then the finite-valued representative of `f` is Gâteaux differentiable on
`interior (effectiveDomain f)` if and only if the Fenchel conjugate `f*`, represented by
`f∗[hf]`, is strictly convex on every nonempty convex subset of `dom (∂ f*)`. -/
theorem gateauxDifferentiableOn_interior_effectiveDomain_iff_strictlyConvexOn_conjugateSubdiffDom
    (hf : f ∈ Γ₀(H))
    (hdom : SetValuedOperator.dom (∂ f) = interior (effectiveDomain f)) :
    GateauxDifferentiableOn (fun x ↦ (f x : EReal).toReal) (interior (effectiveDomain f)) ↔
      ∀ ⦃C : Set H⦄, C.Nonempty → Convex ℝ C →
        C ⊆ SetValuedOperator.dom (∂ (f∗[hf])) →
        StrictlyConvexOn (f∗[hf]) C := by
  constructor
  · intro hdiff C hC_nonempty hC_convex hC_subset
    rcases
        exists_gateaux_gradient_field_with_subdifferential_dom_gamma_zero_conjugate_eq_image
          (f := f) hf hdom hdiff with
      ⟨gradf, hgrad, himage⟩
    have hC_subset_image : C ⊆ gradf '' interior (effectiveDomain f) := by
      -- Equation `(18.31)` rewrites the conjugate subdifferential domain as the gradient image.
      simpa [himage] using hC_subset
    -- Proposition 18.10 now gives strict convexity on every nonempty convex subset of that image.
    exact
      gammaZeroConjugate_strictlyConvexOn_of_hasGateauxDerivativeOn
        (f := f) (hf := hf) (gradf := gradf) hgrad hC_nonempty hC_convex hC_subset_image
  · intro hstrict x hx
    rcases subdifferential_eq_singleton_of_mem_interior_effectiveDomain
        (f := f) hf hstrict hx with
      ⟨u, hsub⟩
    have hgateaux :
        HasGateauxDerivativeAt
          (fun z ↦ (f z : EReal).toReal) (InnerProductSpace.toDualMap ℝ H u) x := by
      -- The singleton fiber now determines the whole-space Gâteaux derivative at `x`.
      exact
        hasGateauxDerivativeAt_of_singleton_subdifferential_on_interior
          (f := f) hf hx hsub
    refine ⟨InnerProductSpace.toDualMap ℝ H u, ?_⟩
    -- Openness of `interior (effectiveDomain f)` turns that into the required within-set form.
    exact
      hasGateauxDerivativeWithinAt_of_hasGateauxDerivativeAt_on_interior
        (f := f) hx hgateaux

/-- Under the same hypotheses, if `f` is Gâteaux differentiable on
`interior (effectiveDomain f)`, then there exists a Gâteaux gradient field `gradf` on
`interior (effectiveDomain f)` whose image is exactly the owner domain
`dom (∂ (f∗[hf]))`. -/
theorem
    subdifferentialDom_gammaZeroConjugate_eq_gradientImage_of_gateauxDifferentiableOn
    (hf : f ∈ Γ₀(H))
    (hdom : SetValuedOperator.dom (∂ f) = interior (effectiveDomain f))
    (hdiff :
      GateauxDifferentiableOn
        (fun x ↦ (f x : EReal).toReal)
        (interior (effectiveDomain f))) :
    ∃ gradf : H → H,
      HasGateauxDerivativeOn
        (fun x ↦ (f x : EReal).toReal)
        (fun x ↦ InnerProductSpace.toDualMap ℝ H (gradf x))
        (interior (effectiveDomain f)) ∧
      SetValuedOperator.dom (∂ (f∗[hf])) = gradf '' interior (effectiveDomain f) := by
  -- This is the formal equation `(18.31)` extracted from the source proof.
  exact
    exists_gateaux_gradient_field_with_subdifferential_dom_gamma_zero_conjugate_eq_image
      (f := f) hf hdom hdiff

end DifferentiabilityAndStrictConvexity

end ERealFunction
