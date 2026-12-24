/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Lemma_2_64
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Theorem_20_25
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.ForwardBackwardSplitting
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Definition_29_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap30.Corollary_30_12

open Filter SetValuedOperator
open scoped Gradient InnerProductSpace Pointwise SetValuedOperator Topology

universe u

namespace ERealFunction

noncomputable section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private abbrev haugazeauProximalGradientOperator
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) : H → H :=
  fun x ↦ (1 / 2 : ℝ) •
    (x + forwardBackwardSplittingOperator (∂ f)
      (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) (∇ g) γ x)

/-- Helper for Example 30.13: the resolvent of `∂ f` is the proximity operator of `f`. -/
private theorem resolventMap_subdifferential_eq_prox
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) (γ : PosReal) (z : H) :
    resolventMap (∂ f) (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) γ z =
      Prox[γ, f, hf] z := by
  obtain ⟨p, hp⟩ : ∃ p, p =
      resolventMap (∂ f) (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) γ z := ⟨_, rfl⟩
  rw [← hp]
  have hmem : p ∈ J[((γ : ℝ) • (∂ f))] z := by
    rw [resolvent_smul_eq_singleton_resolventMap_of_maximal (∂ f)
      (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) γ z, hp]
    exact Set.mem_singleton _
  have hgraph : (γ : ℝ)⁻¹ • (z - p) ∈ (∂ f) p :=
    (mem_resolvent_smul_iff_mem_graph (∂ f) γ z p).1 hmem
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (smul_mem_gammaZero f hf γ) z p).2 ?_
  rw [subdifferential_posReal_smul_eq_smul]
  exact ⟨(γ : ℝ)⁻¹ • (z - p), hgraph, smul_inv_smul₀ γ.2.ne' _⟩

private theorem haugazeauProximalGradientOperator_apply
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x : H) :
    haugazeauProximalGradientOperator f hf g γ x =
      (1 / 2 : ℝ) • (x + Prox[γ, f, hf] (x - (γ : ℝ) • ∇ g x)) := by
  change (1 / 2 : ℝ) •
      (x +
        resolventMap (∂ f) (subdifferential_isMaximallyMonotone_of_mem_gammaZero hf) γ
          (x - (γ : ℝ) • ∇ g x)) =
    (1 / 2 : ℝ) • (x + Prox[γ, f, hf] (x - (γ : ℝ) • ∇ g x))
  rw [resolventMap_subdifferential_eq_prox hf γ]

/-- The Haugazeau proximal-gradient orbit from Example 30.13, with recursion
`xₙ₊₁ = Q(x₀, xₙ, zₙ)` and `zₙ = (1 / 2) (xₙ + Prox_{γ f} (xₙ - γ ∇ g(xₙ)))`. -/
def haugazeauProximalGradientOrbit
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x0 : H) : ℕ → H
  | 0 => x0
  | n + 1 =>
      let xn := haugazeauProximalGradientOrbit f hf g γ x0 n
      specialPolyhedronQ x0 xn (haugazeauProximalGradientOperator f hf g γ xn)

/-- The forward sequence `yₙ = xₙ - γ ∇ g(xₙ)` attached to the Haugazeau proximal-gradient
orbit. -/
def haugazeauProximalGradientForwardSequence
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x0 : H) : ℕ → H :=
  fun n ↦
    haugazeauProximalGradientOrbit f hf g γ x0 n -
      (γ : ℝ) • ∇ g (haugazeauProximalGradientOrbit f hf g γ x0 n)

/-- The midpoint sequence `zₙ = (1 / 2) (xₙ + Prox_{γ f} yₙ)` attached to the Haugazeau
proximal-gradient orbit. -/
def haugazeauProximalGradientMidpointSequence
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x0 : H) : ℕ → H :=
  fun n ↦
    haugazeauProximalGradientOperator f hf g γ
      (haugazeauProximalGradientOrbit f hf g γ x0 n)

/-- The Haugazeau proximal-gradient orbit starts at the prescribed initial point. -/
@[simp] theorem haugazeauProximalGradientOrbit_zero
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x0 : H) :
    haugazeauProximalGradientOrbit f hf g γ x0 0 = x0 := by
  rfl

/-- The forward sequence is given by `yₙ = xₙ - γ ∇ g(xₙ)`. -/
theorem haugazeauProximalGradientForwardSequence_eq
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x0 : H) (n : ℕ) :
    haugazeauProximalGradientForwardSequence f hf g γ x0 n =
      haugazeauProximalGradientOrbit f hf g γ x0 n -
        (γ : ℝ) • ∇ g (haugazeauProximalGradientOrbit f hf g γ x0 n) := by
  rfl

/-- The midpoint sequence is given by `zₙ = (1 / 2) (xₙ + Prox_{γ f} yₙ)`. -/
theorem haugazeauProximalGradientMidpointSequence_eq
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x0 : H) (n : ℕ) :
    haugazeauProximalGradientMidpointSequence f hf g γ x0 n =
      (1 / 2 : ℝ) •
        (haugazeauProximalGradientOrbit f hf g γ x0 n +
          Prox[γ, f, hf] (haugazeauProximalGradientForwardSequence f hf g γ x0 n)) := by
  rw [haugazeauProximalGradientMidpointSequence, haugazeauProximalGradientOperator_apply]
  rfl

/-- The Haugazeau proximal-gradient orbit satisfies the source recursion
`xₙ₊₁ = Q(x₀, xₙ, zₙ)`. -/
@[simp] theorem haugazeauProximalGradientOrbit_succ
    (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (γ : PosReal) (x0 : H) (n : ℕ) :
    haugazeauProximalGradientOrbit f hf g γ x0 (n + 1) =
      specialPolyhedronQ x0
        (haugazeauProximalGradientOrbit f hf g γ x0 n)
        (haugazeauProximalGradientMidpointSequence f hf g γ x0 n) := by
  simp [haugazeauProximalGradientOrbit, haugazeauProximalGradientMidpointSequence]

/-- Helper for Example 30.13: the right difference quotients of a differentiable function converge
to the inner product of the direction with the gradient. -/
private theorem tendsto_slope_gradient {g : H → ℝ} (hdiff : Differentiable ℝ g) (x v : H) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (g (x + t • v) - g x)) (𝓝[>] 0) (𝓝 ⟪v, ∇ g x⟫_ℝ) := by
  have h := ((hdiff x).hasGradientAt.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at h
  exact h

/-- Helper for Example 30.13: a differentiable convex function lies above its linearizations. -/
private theorem add_inner_gradient_le {g : H → ℝ} (hconv : _root_.ConvexOn ℝ Set.univ g)
    (hdiff : Differentiable ℝ g) (x y : H) : g x + ⟪y - x, ∇ g x⟫_ℝ ≤ g y := by
  have hle : ⟪y - x, ∇ g x⟫_ℝ ≤ g y - g x := by
    refine le_of_tendsto (tendsto_slope_gradient hdiff x (y - x)) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt, smul_eq_mul, smul_eq_mul] at hc
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  linarith

/-- Helper for Example 30.13: with a `β⁻¹`-Lipschitz gradient, the gap to the linearization
controls the squared difference of the gradients. -/
private theorem add_inner_add_norm_sq_gradient_le {g : H → ℝ} {β : PosReal}
    (hconv : _root_.ConvexOn ℝ Set.univ g) (hdiff : Differentiable ℝ g)
    (hgrad : LipschitzWith (Real.toNNReal ((β : ℝ)⁻¹)) (∇ g)) (x y : H) :
    g x + ⟪y - x, ∇ g x⟫_ℝ + (β : ℝ) / 2 * ‖∇ g y - ∇ g x‖ ^ 2 ≤ g y := by
  obtain ⟨d, hd⟩ : ∃ d, d = ∇ g y - ∇ g x := ⟨_, rfl⟩
  -- Compare the linearization at `x` with the descent estimate at `y`, both at `y - β • d`.
  have h₁ := add_inner_gradient_le hconv hdiff x (y - (β : ℝ) • d)
  have h₂ := (abs_le.1 (abs_sub_sub_inner_gradientWithin_le_half_mul (U := Set.univ) (f := g)
    (β := Real.toNNReal ((β : ℝ)⁻¹)) isOpen_univ convex_univ hdiff.differentiableOn
    (by rw [gradientWithin_univ]; exact hgrad.lipschitzOnWith) (Set.mem_univ y)
    (Set.mem_univ (y - (β : ℝ) • d)))).2
  have e₁ : y - (β : ℝ) • d - y = -((β : ℝ) • d) := by abel
  have e₂ : y - (β : ℝ) • d - x = (y - x) - (β : ℝ) • d := by abel
  have e₃ : (β : ℝ) * ⟪d, ∇ g y⟫_ℝ - (β : ℝ) * ⟪d, ∇ g x⟫_ℝ = (β : ℝ) * ‖d‖ ^ 2 := by
    rw [← mul_sub, ← inner_sub_right, ← hd, real_inner_self_eq_norm_sq]
  have e₄ : (β : ℝ)⁻¹ / 2 * ((β : ℝ) ^ 2 * ‖d‖ ^ 2) = (β : ℝ) / 2 * ‖d‖ ^ 2 := by
    have hβ : (β : ℝ) ≠ 0 := β.2.ne'
    field_simp
  rw [gradientWithin_univ, Real.coe_toNNReal _ (inv_nonneg.2 β.2.le), e₁, inner_neg_left,
    real_inner_smul_left, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, e₄] at h₂
  rw [e₂, inner_sub_left, real_inner_smul_left] at h₁
  rw [← hd]
  linarith

/-- Helper for Example 30.13: a convex function with `β⁻¹`-Lipschitz gradient has a `β`-cocoercive
gradient. -/
private theorem cocoerciveOn_gradient {g : H → ℝ} {β : PosReal}
    (hconv : _root_.ConvexOn ℝ Set.univ g) (hdiff : Differentiable ℝ g)
    (hgrad : LipschitzWith (Real.toNNReal ((β : ℝ)⁻¹)) (∇ g)) :
    CocoerciveOn (β : ℝ) (Set.univ : Set H) (fun x ↦ ∇ g x) := by
  refine ⟨β.2, fun x y ↦ ?_⟩
  have h₁ := add_inner_add_norm_sq_gradient_le hconv hdiff hgrad (x : H) y
  have h₂ := add_inner_add_norm_sq_gradient_le hconv hdiff hgrad (y : H) x
  rw [norm_sub_rev (∇ g (y : H)), ← neg_sub (x : H) y, inner_neg_left] at h₁
  change (β : ℝ) * ‖∇ g (x : H) - ∇ g (y : H)‖ ^ 2 ≤
    ⟪(x : H) - y, ∇ g (x : H) - ∇ g (y : H)⟫_ℝ
  rw [inner_sub_right]
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Example 30.13: on the effective domain, `f` is the coercion of its real value. -/
private theorem coe_toReal_of_mem_effectiveDomain {f : H → Set.Ioi (⊥ : EReal)} {y : H}
    (hy : y ∈ effectiveDomain f) : (((f y : EReal).toReal : ℝ) : EReal) = f y :=
  EReal.coe_toReal (ne_of_lt hy) (ne_of_gt (f y).2)

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Helper for Example 30.13: minimizers of `f + g`, written out. -/
private theorem mem_argmin_add_toEReal_iff (f : H → Set.Ioi (⊥ : EReal)) (g : H → ℝ) (x : H) :
    x ∈ Argmin (f + g.toEReal).asEReal ↔
      ∀ y, (f x : EReal) + ((g x : ℝ) : EReal) ≤ (f y : EReal) + ((g y : ℝ) : EReal) := by
  rw [mem_argmin_iff, isMinOn_univ_iff]
  rfl

/-- Helper for Example 30.13: a minimizer of `f + g` lies in the effective domain of `f`. -/
private theorem mem_effectiveDomain_of_forall_le {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : H → ℝ} {x : H}
    (hx : ∀ y, (f x : EReal) + ((g x : ℝ) : EReal) ≤ (f y : EReal) + ((g y : ℝ) : EReal)) :
    x ∈ effectiveDomain f := by
  obtain ⟨y, hy⟩ := hf.2.1
  by_contra hnot
  have htop : (f x : EReal) = ⊤ := not_lt_top_iff.1 hnot
  have h := hx y
  rw [htop, EReal.top_add_coe, ← coe_toReal_of_mem_effectiveDomain hy,
    ← EReal.coe_add] at h
  exact absurd h (not_le.2 (EReal.coe_lt_top _))

/-- Helper for Example 30.13: at a minimizer of `f + g`, the negative gradient of `g` is a
subgradient of `f`. -/
private theorem neg_gradient_mem_subdifferential_of_forall_le
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {g : H → ℝ} (hdiff : Differentiable ℝ g)
    {x : H} (hx : ∀ y, (f x : EReal) + ((g x : ℝ) : EReal) ≤ (f y : EReal) + ((g y : ℝ) : EReal)) :
    -∇ g x ∈ (∂ f) x := by
  have hxdom := mem_effectiveDomain_of_forall_le hf hx
  have hconvf := hf.2.toReal_convexOn_effectiveDomain
  refine (mem_subdifferential_iff _ _ _).2 fun y ↦ ?_
  change (⟪y - x, -∇ g x⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal)
  by_cases hy : y ∈ effectiveDomain f
  · -- Compare the values on the segment from `x` to `y` and let the parameter tend to `0`.
    have hle : -⟪y - x, ∇ g x⟫_ℝ ≤ (f y : EReal).toReal - (f x : EReal).toReal := by
      refine le_of_tendsto (tendsto_slope_gradient hdiff x (y - x)).neg ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      have hc := hconvf.2 hxdom hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hdom := hconvf.1 hxdom hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
      rw [hpt] at hc hdom
      have hmin := hx (x + t • (y - x))
      rw [← coe_toReal_of_mem_effectiveDomain hxdom, ← coe_toReal_of_mem_effectiveDomain hdom,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      simp only [smul_eq_mul] at hc
      rw [← mul_neg, inv_mul_le_iff₀ ht.1]
      linarith
    have hreal : ⟪y - x, -∇ g x⟫_ℝ + (f x : EReal).toReal ≤ (f y : EReal).toReal := by
      rw [inner_neg_right]
      linarith
    rw [← coe_toReal_of_mem_effectiveDomain hxdom, ← coe_toReal_of_mem_effectiveDomain hy]
    exact_mod_cast hreal
  · have htop : (f y : EReal) = ⊤ := not_lt_top_iff.1 hy
    rw [htop]
    exact le_top

/-- Helper for Example 30.13: conversely, if the negative gradient of `g` is a subgradient of `f`
at `x`, then `x` minimizes `f + g`. -/
private theorem forall_le_of_neg_gradient_mem_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)} {g : H → ℝ} (hconv : _root_.ConvexOn ℝ Set.univ g)
    (hdiff : Differentiable ℝ g) {x : H} (hx : -∇ g x ∈ (∂ f) x) (y : H) :
    (f x : EReal) + ((g x : ℝ) : EReal) ≤ (f y : EReal) + ((g y : ℝ) : EReal) := by
  have h : (⟪y - x, -∇ g x⟫_ℝ : EReal) + (f x : EReal) ≤ (f y : EReal) :=
    (mem_subdifferential_iff _ _ _).1 hx y
  by_cases hy : (f y : EReal) = ⊤
  · rw [hy, EReal.top_add_coe]
    exact le_top
  have hxtop : (f x : EReal) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_add_top] at h
    exact hy (top_le_iff.1 h)
  rw [← coe_toReal_of_mem_effectiveDomain (lt_top_iff_ne_top.2 hxtop),
    ← coe_toReal_of_mem_effectiveDomain (lt_top_iff_ne_top.2 hy)] at h ⊢
  have hreal : ⟪y - x, -∇ g x⟫_ℝ + (f x : EReal).toReal ≤ (f y : EReal).toReal := by
    exact_mod_cast h
  rw [inner_neg_right] at hreal
  have hg := add_inner_gradient_le hconv hdiff x y
  have hsum : (f x : EReal).toReal + g x ≤ (f y : EReal).toReal + g y := by linarith
  exact_mod_cast hsum

/-- Helper for Example 30.13: for a convex differentiable real-valued `g`, the minimizer set of
`f + g` agrees with the zero set of `∂ f + ∇ g`. -/
theorem argmin_add_toEReal_eq_haugazeauProximalGradient_zeroSet
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : H → ℝ} (hconv : _root_.ConvexOn ℝ Set.univ g) (hdiff : Differentiable ℝ g) :
    Argmin (f + g.toEReal).asEReal =
      ((∂ f) + (∇ g).toSetValuedOperator).zeros := by
  ext x
  rw [mem_argmin_add_toEReal_iff, mem_zeros_iff]
  constructor
  · intro hx
    have hg : ∇ g x ∈ (∇ g).toSetValuedOperator x := by
      rw [Function.toSetValuedOperator_apply]
      exact Set.mem_singleton _
    exact ⟨-∇ g x, neg_gradient_mem_subdifferential_of_forall_le hf hdiff hx, ∇ g x, hg,
      neg_add_cancel _⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    rw [Function.toSetValuedOperator_apply] at hv
    have hv' : v = ∇ g x := hv
    have hu' : u = -∇ g x := by
      rw [← hv']
      exact eq_neg_of_add_eq_zero_left huv
    rw [hu'] at hu
    exact forall_le_of_neg_gradient_mem_subdifferential hconv hdiff hu

/-- Helper for Example 30.13: under the standing convexity hypotheses and nonemptiness of the
minimizer set, `Argmin (f + g)` is Chebyshev. -/
theorem isChebyshev_argmin_add_toEReal_of_haugazeauProximalGradient
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : H → ℝ} (hconv : _root_.ConvexOn ℝ Set.univ g) (hdiff : Differentiable ℝ g)
    (hargmin : (Argmin (f + g.toEReal).asEReal).Nonempty) :
    IsChebyshev (Argmin (f + g.toEReal).asEReal) := by
  obtain ⟨x₀, hx₀⟩ := hargmin
  have hmin := (mem_argmin_add_toEReal_iff f g x₀).1 hx₀
  refine isChebyshev_of_nonempty_isClosed_convex ⟨x₀, hx₀⟩ ?_ ?_
  · -- The minimizers form a lower level set of the lower semicontinuous sum.
    have hset : Argmin (f + g.toEReal).asEReal =
        (fun x ↦ (f x : EReal) + ((g x : ℝ) : EReal)) ⁻¹'
          Set.Iic ((f x₀ : EReal) + ((g x₀ : ℝ) : EReal)) := by
      ext x
      rw [mem_argmin_add_toEReal_iff]
      exact ⟨fun h ↦ h x₀, fun h y ↦ le_trans h (hmin y)⟩
    rw [hset]
    have hlsc : LowerSemicontinuous fun x ↦ (f x : EReal) + ((g x : ℝ) : EReal) :=
      hf.1.add' (continuous_coe_real_ereal.comp hdiff.continuous).lowerSemicontinuous
        fun x ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    exact hlsc.isClosed_preimage _
  · intro x hx y hy a b ha hb hab
    rw [mem_argmin_add_toEReal_iff] at hx hy ⊢
    have hxdom := mem_effectiveDomain_of_forall_le hf hx
    have hydom := mem_effectiveDomain_of_forall_le hf hy
    have hconvf := hf.2.toReal_convexOn_effectiveDomain
    have hzdom := hconvf.1 hxdom hydom ha hb hab
    have hfz := hconvf.2 hxdom hydom ha hb hab
    have hgz := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hfz hgz
    -- Both end points have the same value, and the value is convex along the segment.
    have hxy := le_antisymm (hx y) (hy x)
    rw [← coe_toReal_of_mem_effectiveDomain hxdom, ← coe_toReal_of_mem_effectiveDomain hydom,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hxy
    refine fun w ↦ le_trans ?_ (hx w)
    rw [← coe_toReal_of_mem_effectiveDomain hzdom, ← coe_toReal_of_mem_effectiveDomain hxdom,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    calc (f (a • x + b • y) : EReal).toReal + g (a • x + b • y)
        ≤ a * ((f x : EReal).toReal + g x) + b * ((f y : EReal).toReal + g y) := by linarith
      _ = (f x : EReal).toReal + g x := by rw [← hxy, ← add_mul, hab, one_mul]

/-- Example 30.13: let `f ∈ Γ₀(H)`, let `β ∈ ℝ_{++}`, let `g : H → ℝ` be convex and
differentiable with `(1 / β)`-Lipschitz gradient, let `γ ∈ ]0, 2β[`, suppose
`Argmin (f + g) ≠ ∅`, let `x₀ ∈ H`, and define the sequences `xₙ`, `yₙ`, and `zₙ` by
`yₙ = xₙ - γ ∇ g(xₙ)`, `zₙ = (1 / 2) (xₙ + Prox_{γ f} yₙ)`, and
`xₙ₊₁ = Q(x₀, xₙ, zₙ)`. Then `xₙ → P_{Argmin (f + g)} x₀`, written here on the project API as
convergence of `haugazeauProximalGradientOrbit` to the metric projection of `x₀` onto
`Argmin (f + g.toEReal).asEReal`. -/
theorem tendsto_haugazeauProximalGradientOrbit_to_projection_argmin
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (g : H → ℝ) (β γ : PosReal)
    (hconv : _root_.ConvexOn ℝ Set.univ g) (hdiff : Differentiable ℝ g)
    (hgrad :
      LipschitzWith (Real.toNNReal ((β : ℝ)⁻¹)) (∇ g))
    (hγ : (γ : ℝ) < 2 * (β : ℝ))
    (hargmin : (Argmin (f + g.toEReal).asEReal).Nonempty)
    (x0 : H) :
    Tendsto (haugazeauProximalGradientOrbit f hf g γ x0) atTop
      (𝓝
        (P[Argmin (f + g.toEReal).asEReal,
          isChebyshev_argmin_add_toEReal_of_haugazeauProximalGradient
            hf hconv hdiff hargmin] x0)) := by
  -- Specialize Corollary 30.12 to `A = ∂ f` and `B = ∇ g`.
  have hA := subdifferential_isMaximallyMonotone_of_mem_gammaZero hf
  have hzeros := argmin_add_toEReal_eq_haugazeauProximalGradient_zeroSet hf hconv hdiff
  have hzero : (((∂ f) + (∇ g).toSetValuedOperator).zeros).Nonempty := by
    rw [← hzeros]
    exact hargmin
  have hlimit := haugazeauForwardBackwardOrbit_tendsto_projection_zeroSet (∂ f) hA (∇ g) β γ
    (cocoerciveOn_gradient hconv hdiff hgrad) hγ hzero x0
  have horbit : haugazeauForwardBackwardOrbit (∂ f) hA (∇ g) γ x0 =
      haugazeauProximalGradientOrbit f hf g γ x0 := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [haugazeauForwardBackwardOrbit_succ, haugazeauProximalGradientOrbit_succ,
        haugazeauForwardBackwardMidpointSequence, haugazeauProximalGradientMidpointSequence, ih,
        haugazeauForwardBackwardOperator_apply]
      rfl
  rw [horbit] at hlimit
  have hproj : ∀ {D D' : Set H} (hD : IsChebyshev D) (hD' : IsChebyshev D'), D = D' →
      P[D, hD] x0 = P[D', hD'] x0 := by
    rintro D _ hD hD' rfl
    rfl
  rwa [hproj _ (isChebyshev_argmin_add_toEReal_of_haugazeauProximalGradient
    hf hconv hdiff hargmin) hzeros.symm] at hlimit

end

end ERealFunction
