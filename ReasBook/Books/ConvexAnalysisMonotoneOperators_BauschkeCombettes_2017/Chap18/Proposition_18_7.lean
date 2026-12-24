/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Definition_1_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Fact_6_14
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_27
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_48
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Proposition_18_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap18.Proposition_18_6

open scoped Gradient
open scoped InnerProductSpace Pointwise
open InnerProductSpace

universe u

namespace ERealFunction

section DifferentiabilityOfInfimalConvolutions

variable {H : Type u} [NormedAddCommGroup H]
variable {f g : H → Set.Ioi (⊥ : EReal)}
variable {x y gradf : H}

/-- Helper for Proposition 18.7: a point of the local continuity set belongs to the effective
domain. -/
lemma mem_effectiveDomain_of_mem_cont_local
    {f : H → Set.Ioi (⊥ : EReal)} {z : H} (hz : z ∈ cont f) :
    z ∈ effectiveDomain f := by
  -- Evaluate the defining ball witness at its center.
  rcases (mem_cont_iff f z).1 hz with ⟨ρ, hρ, hball, _⟩
  exact hball (Metric.mem_ball_self hρ)

/-- Helper for Proposition 18.7: a point of the local continuity set is an interior effective-domain
point. -/
lemma mem_interior_effectiveDomain_of_mem_cont_local
    {f : H → Set.Ioi (⊥ : EReal)} {z : H} (hz : z ∈ cont f) :
    z ∈ interior (effectiveDomain f) := by
  -- The defining ball witness is already an open neighborhood inside the effective domain.
  rcases (mem_cont_iff f z).1 hz with ⟨ρ, hρ, hball, _⟩
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Metric.ball_mem_nhds z hρ) hball

/-- Helper for Proposition 18.7: the local continuity-set owner repackages directly into the
Chapter 16 continuity-on-effective-domain owner. -/
lemma continuousAtOnEffectiveDomain_of_mem_cont_local
    {f : H → Set.Ioi (⊥ : EReal)} {z : H} (hz : z ∈ cont f) :
    ContinuousAtOnEffectiveDomain f z := by
  -- The ball witness gives effective-domain membership, and ambient continuity restricts.
  rcases (mem_cont_iff f z).1 hz with ⟨ρ, hρ, hball, hcont⟩
  exact ⟨hball (Metric.mem_ball_self hρ), hcont.continuousWithinAt⟩

variable [InnerProductSpace ℝ H] [CompleteSpace H]

local notation:70 f " □ₑ " g =>
  ERealFunction.infimalConvolution (fun z ↦ (f z : EReal)) (fun z ↦ (g z : EReal))

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Proposition 18.7: once the infimal convolution value at `x` is known to be finite,
the exact splitting at `y` forces both summands to be finite. -/
lemma summands_lt_top_of_infimalConvolution_value_eq_of_mem_dom
    {f g : H → Set.Ioi (⊥ : EReal)} {x y : H}
    (hx : x ∈ dom (f □ₑ g))
    (hEq : (f □ₑ g) x = (f y : EReal) + (g (x - y) : EReal)) :
    (f y : EReal) < ⊤ ∧ (g (x - y) : EReal) < ⊤ := by
  -- The exact value is finite because `x` lies in the domain of `f □ g`.
  have hsum_top : ((f y : EReal) + (g (x - y) : EReal)) ≠ ⊤ := by
    rw [← hEq]
    exact ne_of_lt ((mem_dom_iff (f □ₑ g) x).mp hx)
  have hfy_bot : (f y : EReal) ≠ ⊥ := ne_of_gt (f y).2
  have hgy_bot : (g (x - y) : EReal) ≠ ⊥ := ne_of_gt (g (x - y)).2
  -- Split finiteness of the sum into finiteness of each summand.
  have hparts := (EReal.add_ne_top_iff_ne_top₂ hfy_bot hgy_bot).1 hsum_top
  exact ⟨lt_of_le_of_ne le_top hparts.1, lt_of_le_of_ne le_top hparts.2⟩

omit [CompleteSpace H] in
/-- Helper for Proposition 18.7: a local Fréchet-differentiability witness upgrades to the source
Chapter 17 Gâteaux-differentiability owner. -/
lemma gateauxDifferentiableAt_of_mem_cont_and_differentiableAt
    {f : H → Set.Ioi (⊥ : EReal)} {z : H}
    (hzcont : z ∈ cont f)
    (hzdiff : DifferentiableAt ℝ (fun w ↦ (f w : EReal).toReal) z) :
    GateauxDifferentiableAt f z := by
  rcases (mem_cont_iff f z).1 hzcont with ⟨ρ, hρ, hball, _⟩
  -- Restrict the ambient Fréchet derivative to the continuity ball inside the effective domain.
  refine GateauxDifferentiableAt.of_toRealWithin_subset_effectiveDomain
    (x := z) (U := Metric.ball z ρ) (Metric.mem_ball_self hρ) hball ?_
  rw [gateauxDifferentiableWithinAt_iff_exists_hasGateauxDerivativeWithinAt]
  refine ⟨fderiv ℝ (fun w ↦ (f w : EReal).toReal) z, ?_⟩
  exact
    hzdiff.hasFDerivAt.hasFDerivWithinAt.hasGateauxDerivativeWithinAt
      (Metric.ball_mem_nhds z hρ)

/-- Helper for Proposition 18.7: by Baire's theorem, a point in the core of the effective domain of
a function in `Γ₀(H)` is an interior point of that domain. -/
private theorem mem_interior_effectiveDomain_of_mem_core_of_mem_gammaZero
    (hf : f ∈ Γ₀(H)) (hy : y ∈ Set.core (effectiveDomain f)) :
    y ∈ interior (effectiveDomain f) := by
  obtain ⟨hydom, hcone⟩ := Set.mem_core_iff.1 hy
  have hconvex : Convex ℝ (effectiveDomain f) := hf.2.convex_effectiveDomain
  have hscale : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by positivity
  -- The closed sets of all `z` with `f (y + z / (n + 1)) ≤ n` cover the space.
  let T : ℕ → Set H := fun n ↦ {z | (f (y + ((n : ℝ) + 1)⁻¹ • z) : EReal) ≤ (n : ℝ)}
  have hclosed : ∀ n, IsClosed (T n) := fun n ↦
    ((lowerSemicontinuous_iff_isClosed_preimage.1 hf.1) ((n : ℝ) : EReal)).preimage
      (continuous_const.add (continuous_const.smul continuous_id))
  have hcover : ⋃ n, T n = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    have hz : z ∈ ConvexCone.hull ℝ (effectiveDomain f - {y}) := by
      rw [← SetLike.mem_coe, ← Set.cone_def, hcone]
      exact Set.mem_univ z
    obtain ⟨r, hr, _, ⟨c, hc, y', hy', rfl⟩, rfl⟩ :=
      (ConvexCone.mem_hull_of_convex (hconvex.sub (convex_singleton y))).1 hz
    rw [Set.mem_singleton_iff.1 hy']
    obtain ⟨n, hn⟩ := exists_nat_ge (max r (max (f y : EReal).toReal (f c : EReal).toReal))
    have hrn : r ≤ n := (le_max_left _ _).trans hn
    have hyn : (f y : EReal).toReal ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hcn : (f c : EReal).toReal ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    -- The point `y + r (c - y) / (n + 1)` lies on the segment from `y` to `c`.
    have hs0 : 0 ≤ ((n : ℝ) + 1)⁻¹ * r := (mul_pos (hscale n) hr).le
    have hs1 : ((n : ℝ) + 1)⁻¹ * r ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have hpoint : y + ((n : ℝ) + 1)⁻¹ • r • (c - y) =
        (1 - ((n : ℝ) + 1)⁻¹ * r) • y + (((n : ℝ) + 1)⁻¹ * r) • c := by
      rw [smul_smul, smul_sub, sub_smul, one_smul]
      abel
    have hmem : y + ((n : ℝ) + 1)⁻¹ • r • (c - y) ∈ effectiveDomain f := by
      rw [hpoint]
      exact hconvex hydom hc (sub_nonneg.2 hs1) hs0 (by ring)
    have hjensen := hf.2.toReal_convexOn_effectiveDomain.2 hydom hc (sub_nonneg.2 hs1) hs0
      (by ring)
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    change (f (y + ((n : ℝ) + 1)⁻¹ • r • (c - y)) : EReal) ≤ (n : ℝ)
    rw [← EReal.coe_toReal (mem_effectiveDomain_iff.1 hmem).ne (f _).2.ne', EReal.coe_le_coe_iff,
      hpoint]
    refine hjensen.trans ?_
    rw [smul_eq_mul, smul_eq_mul]
    nlinarith
  obtain ⟨n, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  -- Rescaling an interior point of one of these sets gives an interior point of the domain.
  let e : H ≃ₜ H :=
    (Homeomorph.smulOfNeZero ((n : ℝ) + 1)⁻¹ (hscale n).ne').trans (Homeomorph.addLeft y)
  have hsubset : T n ⊆ e ⁻¹' effectiveDomain f := fun w hw ↦
    mem_effectiveDomain_iff.2 (lt_of_le_of_lt hw (EReal.coe_lt_top _))
  have hnonempty : (interior (effectiveDomain f)).Nonempty := by
    refine ⟨e z, ?_⟩
    have h := interior_mono hsubset hz
    rwa [← e.preimage_interior] at h
  rw [interior_eq_core_of_convex_nonempty_interior hconvex hnonempty]
  exact hy

/-- Helper for Proposition 18.7: if `f □ g` is finite and exact at `x` with minimizer `y`, and `y`
is an interior point of the effective domain of `f`, then `f □ g` is continuous at `x`. -/
private theorem mem_cont_properIoi_infimalConvolution_of_mem_interior
    (hproper : IsProper (f □ₑ g)) (hgamma : (f □ₑ g) ∈ Γ(H)) (hx : x ∈ dom (f □ₑ g))
    (hEq : (f □ₑ g) x = (f y : EReal) + (g (x - y) : EReal))
    (hy : y ∈ interior (effectiveDomain f)) :
    x ∈ cont (properIoi (f □ₑ g) hproper) := by
  have hgy := (summands_lt_top_of_infimalConvolution_value_eq_of_mem_dom hx hEq).2
  refine continuousPoint_of_mem_interior_effectiveDomain_of_mem_gammaZero
    (properIoi_mem_gammaZero_of_mem_gamma hproper hgamma) ?_
  -- Near `x`, use the points near `y` together with the fixed second summand `x - y`.
  have hlim : Filter.Tendsto (fun z : H ↦ z - (x - y)) (nhds x) (nhds y) := by
    have hcont : Continuous fun z : H ↦ z - (x - y) := by fun_prop
    simpa using hcont.tendsto x
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hlim (mem_interior_iff_mem_nhds.1 hy)] with z hz
  have hzf : (f (z - (x - y)) : EReal) < ⊤ := hz
  have hle : (f □ₑ g) z ≤ (f (z - (x - y)) : EReal) + (g (x - y) : EReal) := by
    refine iInf_le_of_le (z - (x - y)) ?_
    rw [sub_sub_cancel]
  exact hle.trans_lt (EReal.add_lt_top hzf.ne hgy.ne)

/-- Helper for Proposition 18.7: the subdifferential of the packaged infimal convolution at `x` is
the singleton given by the Gâteaux gradient of `f` at `y`. -/
private theorem subdifferential_properIoi_infimalConvolution_eq_singleton
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hproper : IsProper (f □ₑ g)) (hgamma : (f □ₑ g) ∈ Γ(H))
    (hEq : (f □ₑ g) x = (f y : EReal) + (g (x - y) : EReal))
    (hxcont : x ∈ cont (properIoi (f □ₑ g) hproper))
    (hgateaux : GateauxDifferentiableAt f y)
    (hgrad : HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) (toDualMap ℝ H gradf) y) :
    (∂ (properIoi (f □ₑ g) hproper)) x = ({gradf} : Set H) := by
  have hxsub : x ∈ SetValuedOperator.dom (∂ (f □ₑ g)) :=
    (subdifferential_nonempty_and_weaklyCompact_of_continuousPoint _
      (properIoi_mem_gammaZero_of_mem_gamma hproper hgamma).2 hxcont).1
  exact subdifferential_infimalConvolution_eq_singleton_of_mem_dom_of_value_eq_of_gateauxDerivative
    f g hf hg x y gradf hxsub hEq
    (mem_core_effectiveDomain_of_convexOn_of_gateauxDifferentiableAt f hf.2 hgateaux) hgrad

-- Proof sketch: the source Chapter 17 Gâteaux-differentiability owner places `y` in the
-- effective domain with the directional-derivative structure needed by Proposition 17.48. The
-- exact equality `hEq` then forces `x - y ∈ effectiveDomain g`, so the effective-domain formula
-- for the infimal convolution places `x` in
-- `interior (effectiveDomain (properIoi (f □ g) hproper))`. Proposition 16.27 turns that into
-- `x ∈ cont (properIoi (f □ g) hproper)`.
/-- Proposition 18.7 (1): if `f, g ∈ Γ₀(H)`, if the raw infimal convolution `f □ g`
is proper and lies in `Γ(H)`, if it is finite and exact at `x` with minimizer `y`, and if `f`
is Gâteaux differentiable at `y` in the Chapter 17 source sense, then
`x ∈ cont (properIoi (f □ₑ g) hproper)`, equivalently `x` admits a ball contained in
the effective domain of `properIoi (f □ₑ g) hproper` on which the finite real
representative of `f □ g` is continuous. Finiteness at `x` has to be assumed: outside the domain
of `f □ g` the exactness equation can hold as `⊤ = ⊤`. -/
theorem mem_cont_properIoi_infimalConvolution_of_value_eq_of_gateauxDifferentiableAt
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hproper : IsProper (f □ₑ g)) (hgamma : (f □ₑ g) ∈ Γ(H)) (hx : x ∈ dom (f □ₑ g))
    (hEq : (f □ₑ g) x = (f y : EReal) + (g (x - y) : EReal))
    (hgateaux : GateauxDifferentiableAt f y) :
    x ∈ cont (properIoi (f □ₑ g) hproper) :=
  mem_cont_properIoi_infimalConvolution_of_mem_interior hproper hgamma hx hEq
    (mem_interior_effectiveDomain_of_mem_core_of_mem_gammaZero hf
      (mem_core_effectiveDomain_of_convexOn_of_gateauxDifferentiableAt f hf.2 hgateaux))

-- Proof sketch: the source Gâteaux-differentiability hypothesis is transported through the
-- singleton-subdifferential description from Proposition 18.6 and the Chapter 17 bridge back to
-- the source owner at `x`.
/-- Proposition 18.7 (2): under the same hypotheses, the canonical `Γ₀(H)`
repackaging `properIoi (f □ₑ g) hproper` is Gâteaux differentiable at `x`
in the Chapter 17 source sense. -/
theorem gateauxDifferentiableAt_properIoi_infimalConvolution_of_value_eq
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hproper : IsProper (f □ₑ g)) (hgamma : (f □ₑ g) ∈ Γ(H)) (hx : x ∈ dom (f □ₑ g))
    (hEq : (f □ₑ g) x = (f y : EReal) + (g (x - y) : EReal))
    (hgateaux : GateauxDifferentiableAt f y) :
    GateauxDifferentiableAt (properIoi (f □ₑ g) hproper) x := by
  have hxcont := mem_cont_properIoi_infimalConvolution_of_value_eq_of_gateauxDifferentiableAt
    hf hg hproper hgamma hx hEq hgateaux
  obtain ⟨A, hA⟩ := id hgateaux
  -- The Riesz vector of the derivative of `f` at `y` is the Gâteaux gradient there.
  have hriesz : toDualMap ℝ H ((toDual ℝ H).symm A) = A := (toDual ℝ H).apply_symm_apply A
  have hgrad : HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal)
      (toDualMap ℝ H ((toDual ℝ H).symm A)) y := by
    rw [hriesz]
    exact hasGateauxDerivativeAt_toReal_of_forall_hasDirectionalDerivativeAt hA
  have hderiv :=
    hasGateauxDerivativeAt_of_subdifferential_eq_singleton_of_continuousAtOnEffectiveDomain _
      (properIoi_mem_gammaZero_of_mem_gamma hproper hgamma).2 hxcont
      (subdifferential_properIoi_infimalConvolution_eq_singleton hf hg hproper hgamma hEq hxcont
        hgateaux hgrad)
  obtain ⟨ρ, hρ, hball, -⟩ := hxcont
  exact GateauxDifferentiableAt.of_toRealWithin_subset_effectiveDomain (Metric.mem_ball_self hρ)
    hball ⟨_, HasRadialSegmentsAt.of_mem_nhds (Metric.ball_mem_nhds x hρ), hderiv.2⟩

/-- Proposition 18.7 (3), equation (18.28): under the same hypotheses, the Gâteaux gradient of `f`
at `y` is also the Gâteaux gradient at `x` of the finite real representative of the canonical
`Γ₀(H)` repackaging of `f □ g`. The formula is stated with `HasGateauxDerivativeAt`, because
Mathlib's gradient `∇` is defined through the Fréchet derivative and is `0` when `f` is only
Gâteaux differentiable at `y`. -/
theorem hasGateauxDerivativeAt_properIoi_infimalConvolution_of_value_eq
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hproper : IsProper (f □ₑ g)) (hgamma : (f □ₑ g) ∈ Γ(H)) (hx : x ∈ dom (f □ₑ g))
    (hEq : (f □ₑ g) x = (f y : EReal) + (g (x - y) : EReal))
    (hgateaux : GateauxDifferentiableAt f y)
    (hgrad : HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) (toDualMap ℝ H gradf) y) :
    HasGateauxDerivativeAt (fun z ↦ (((properIoi (f □ₑ g) hproper) z : EReal).toReal))
      (toDualMap ℝ H gradf) x := by
  have hxcont := mem_cont_properIoi_infimalConvolution_of_value_eq_of_gateauxDifferentiableAt
    hf hg hproper hgamma hx hEq hgateaux
  exact hasGateauxDerivativeAt_of_subdifferential_eq_singleton_of_continuousAtOnEffectiveDomain _
    (properIoi_mem_gammaZero_of_mem_gamma hproper hgamma).2 hxcont
    (subdifferential_properIoi_infimalConvolution_eq_singleton hf hg hproper hgamma hEq hxcont
      hgateaux hgrad)

/-- Proposition 18.7 (4): if `f` is Fréchet differentiable at `y` in the Chapter 18 source sense,
namely continuous there on its effective domain and Fréchet differentiable through its finite real
representative, then the canonical `Γ₀(H)` repackaging of `f □ g` is Fréchet differentiable at
`x` in the same source sense. -/
theorem differentiableAt_infimalConvolution_toReal_of_value_eq_of_differentiableAt
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hproper : IsProper (f □ₑ g)) (hgamma : (f □ₑ g) ∈ Γ(H)) (hx : x ∈ dom (f □ₑ g))
    (hEq : (f □ₑ g) x = (f y : EReal) + (g (x - y) : EReal))
    (hyFrechet : y ∈ cont f ∧ DifferentiableAt ℝ (fun z ↦ (f z : EReal).toReal) y) :
    x ∈ cont (properIoi (f □ₑ g) hproper) ∧
      DifferentiableAt ℝ
        (fun z ↦ (((properIoi (f □ₑ g) hproper) z : EReal).toReal)) x := by
  obtain ⟨hycont, hydiff⟩ := hyFrechet
  have hgateaux := gateauxDifferentiableAt_of_mem_cont_and_differentiableAt hycont hydiff
  have hxcont := mem_cont_properIoi_infimalConvolution_of_value_eq_of_gateauxDifferentiableAt
    hf hg hproper hgamma hx hEq hgateaux
  refine ⟨hxcont, ?_⟩
  -- The Fréchet gradient `u` of `f` at `y` is a subgradient of `f □ g` at `x`.
  obtain ⟨u, hu⟩ : ∃ u, toDualMap ℝ H u = fderiv ℝ (fun z ↦ (f z : EReal).toReal) y :=
    ⟨(toDual ℝ H).symm _, (toDual ℝ H).apply_symm_apply _⟩
  have hfderiv : HasFDerivAt (fun z ↦ (f z : EReal).toReal) (toDualMap ℝ H u) y := by
    rw [hu]
    exact hydiff.hasFDerivAt
  have hsub : u ∈ (∂ (properIoi (f □ₑ g) hproper)) x := by
    rw [subdifferential_properIoi_infimalConvolution_eq_singleton hf hg hproper hgamma hEq hxcont
      hgateaux hfderiv.hasGateauxDerivativeAt]
    exact Set.mem_singleton u
  -- The remainder of `f □ g` at `x` lies between `0` and the remainder of `f` at `y`.
  suffices hderiv : HasFDerivAt (fun z ↦ (((properIoi (f □ₑ g) hproper) z : EReal).toReal))
      (toDualMap ℝ H u) x from hderiv.differentiableAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hfderiv ⊢
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hfderiv
  have hlim : Filter.Tendsto (fun k : H ↦ y + k) (nhds 0) (nhds y) := by
    have hcont : Continuous fun k : H ↦ y + k := by fun_prop
    simpa using hcont.tendsto 0
  obtain ⟨hfy, hgy⟩ := summands_lt_top_of_infimalConvolution_value_eq_of_mem_dom hx hEq
  filter_upwards [hlim (mem_interior_iff_mem_nhds.1
    (mem_interior_effectiveDomain_of_mem_cont_local hycont))] with k hk
  have hfk : (f (y + k) : EReal) < ⊤ := hk
  have hupper : (f □ₑ g) (x + k) ≤ (f (y + k) : EReal) + (g (x - y) : EReal) := by
    refine iInf_le_of_le (y + k) ?_
    rw [add_sub_add_right_eq_sub]
  have hlower : ((⟪x + k - x, u⟫_ℝ : ℝ) : EReal) + (f □ₑ g) x ≤ (f □ₑ g) (x + k) :=
    (mem_subdifferential_iff _ x u).1 hsub (x + k)
  -- All values are finite, so both inequalities can be read in `ℝ`.
  have hfinite : (f □ₑ g) (x + k) ≠ ⊤ := (hupper.trans_lt (EReal.add_lt_top hfk.ne hgy.ne)).ne
  change ‖((f □ₑ g) (x + k)).toReal - ((f □ₑ g) x).toReal - toDualMap ℝ H u k‖ ≤
    1 * ‖(f (y + k) : EReal).toReal - (f y : EReal).toReal - toDualMap ℝ H u k‖
  rw [hEq] at hlower ⊢
  rw [← EReal.coe_toReal hfinite (hproper.1 _)] at hupper hlower
  rw [← EReal.coe_toReal hfk.ne (f _).2.ne'] at hupper
  rw [← EReal.coe_toReal hfy.ne (f _).2.ne'] at hlower
  rw [← EReal.coe_toReal hgy.ne (g _).2.ne'] at hupper hlower
  rw [EReal.toReal_add hfy.ne (f _).2.ne' hgy.ne (g _).2.ne', toDualMap_apply_apply, one_mul]
  rw [add_sub_cancel_left, real_inner_comm] at hlower
  norm_cast at hupper hlower
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
  linarith

end DifferentiabilityOfInfimalConvolutions

end ERealFunction
