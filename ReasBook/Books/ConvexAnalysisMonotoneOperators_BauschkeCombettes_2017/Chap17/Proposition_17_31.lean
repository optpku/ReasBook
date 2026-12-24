/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Theorem_17_18

open Filter InnerProductSpace
open scoped InnerProductSpace Pointwise Topology

universe u

namespace ERealFunction

section DifferentiabilityOfConvexFunctions

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (f : H → Set.Ioi (⊥ : EReal)) (hconv : ConvexOn f (effectiveDomain f))

/-- Helper for Proposition 17 31: once both endpoint values are finite, the Chapter 17
extended-real quotient is the coercion of the real quotient for `toReal`. -/
private theorem quotient_eq_coe_toReal_of_mem_effectiveDomain
    {x d : H} {α : ℝ} (hx : x ∈ effectiveDomain f) (hα : 0 < α)
    (hαdom : x + α • d ∈ effectiveDomain f) :
    ((f (x + α • d) : EReal) - (f x : EReal)) / α =
      ((((f (x + α • d) : EReal).toReal - (f x : EReal).toReal) / α : ℝ) : EReal) := by
  -- Rewrite both finite `EReal` values through `toReal`, so the quotient becomes a real one.
  have _ : α ≠ 0 := hα.ne'
  have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx)
  have hx_bot : (f x : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f x : EReal) from (f x).2)
  have hαdom_top : (f (x + α • d) : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hαdom)
  have hαdom_bot : (f (x + α • d) : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (f (x + α • d) : EReal) from (f (x + α • d)).2)
  rw [← EReal.coe_toReal hαdom_top hαdom_bot, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_sub, ← EReal.coe_div]
  simp

/-- Helper for Proposition 17 31: a linear family of source directional derivatives upgrades to
the Chapter 2 Gâteaux derivative of the finite real representative. -/
private theorem hasGateauxDerivativeAt_toReal_of_forall_hasDirectionalDerivativeAt
    {x : H} {A : H →L[ℝ] ℝ}
    (hA : ∀ y : H, HasDirectionalDerivativeAt f x y (A y : EReal)) :
    HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) A x := by
  rw [hasGateauxDerivativeAt_iff_tendsto_directionalDifferenceQuotient]
  intro y
  rcases hA y with ⟨hx, hA'⟩
  let q : ℝ → EReal := fun α ↦ ((f (x + α • y) : EReal) - (f x : EReal)) / α
  let r : ℝ → ℝ := fun α ↦ ((f (x + α • y) : EReal).toReal - (f x : EReal).toReal) / α
  have hfinite :
      ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), q α ∈ Set.Ioo (⊥ : EReal) ⊤ := by
    -- The source derivative has finite value, so nearby quotients must stay finite as well.
    refine hA' (isOpen_Ioo.mem_nhds ?_)
    simp
  have hdom :
      ∀ᶠ α in nhdsWithin (0 : ℝ) (Set.Ioi 0), x + α • y ∈ effectiveDomain f := by
    -- If a nearby point left the effective domain, the corresponding quotient would jump to `⊤`.
    filter_upwards [hfinite, self_mem_nhdsWithin] with α hαfinite hα
    rw [mem_effectiveDomain_iff]
    by_contra hαdom
    have hαtop : (f (x + α • y) : EReal) = ⊤ := by
      exact le_antisymm le_top (not_lt.mp hαdom)
    have hx_top : (f x : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hx)
    have hqtop : q α = ⊤ := by
      dsimp [q]
      rw [hαtop, EReal.top_sub hx_top, EReal.top_div_of_pos_ne_top]
      · exact_mod_cast hα
      · exact EReal.coe_ne_top α
    exact hαfinite.2.ne hqtop
  have hEq :
      (fun α ↦ (r α : EReal)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] q := by
    -- Along the effective-domain branch, the source quotient is exactly the cast real quotient.
    filter_upwards [hdom, self_mem_nhdsWithin] with α hαdom hα
    dsimp [q, r]
    simpa using
      (quotient_eq_coe_toReal_of_mem_effectiveDomain f hx hα hαdom).symm
  have hEq' :
      q =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun α ↦ (r α : EReal)) :=
    hEq.symm
  have hcoe :
      Filter.Tendsto (fun α ↦ (r α : EReal)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (A y : EReal)) :=
    Filter.Tendsto.congr' hEq' hA'
  have hreal : Filter.Tendsto r (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) :=
    EReal.tendsto_coe.mp hcoe
  simpa [r, one_div, smul_eq_mul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hreal

/-- An interior point of the effective domain lies in its core. -/
theorem mem_core_effectiveDomain_of_mem_interior {x : H}
    (hx : x ∈ interior (effectiveDomain f)) : x ∈ Set.core (effectiveDomain f) := by
  refine Set.mem_core_iff.2 ⟨interior_subset hx, Set.eq_univ_of_forall fun y ↦ ?_⟩
  -- A short step from `x` in the direction `y` stays in the effective domain.
  have hcont : Continuous fun t : ℝ ↦ x + t • y := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ x + t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, htmem, ht⟩ :=
    ((hlim.eventually_mem (mem_interior_iff_mem_nhds.1 hx)).and self_mem_nhdsWithin).exists
  have hstep : t • y ∈ ConvexCone.hull ℝ (effectiveDomain f - {x}) :=
    ConvexCone.subset_hull ⟨x + t • y, htmem, x, rfl, add_sub_cancel_left _ _⟩
  exact (ConvexCone.smul_mem_iff _ (Set.mem_Ioi.1 ht)).1 hstep

/-- Helper for Proposition 17 31: from a core point of the effective domain, a short step in any
direction stays in the effective domain. -/
private theorem eventually_add_smul_mem_effectiveDomain_of_mem_core
    (hconv : ConvexOn f (effectiveDomain f)) {x : H} (hx : x ∈ Set.core (effectiveDomain f))
    (y : H) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • y ∈ effectiveDomain f := by
  obtain ⟨hxdom, hcone⟩ := Set.mem_core_iff.1 hx
  have hconvex : Convex ℝ (effectiveDomain f) := hconv.convex_effectiveDomain
  have hy : y ∈ ConvexCone.hull ℝ (effectiveDomain f - {x}) := by
    rw [← SetLike.mem_coe, ← Set.cone_def, hcone]
    exact Set.mem_univ y
  -- Write `y = r • (c - x)` with `c` in the effective domain, and use the segment from `x` to `c`.
  obtain ⟨r, hr, _, ⟨c, hc, x', hx', rfl⟩, rfl⟩ :=
    (ConvexCone.mem_hull_of_convex (hconvex.sub (convex_singleton x))).1 hy
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hr)] with t ht
  change x + t • r • (c - x') ∈ effectiveDomain f
  rw [Set.mem_singleton_iff.1 hx', smul_smul]
  refine hconvex.add_smul_sub_mem hxdom hc ⟨(mul_pos ht.1 hr).le, ?_⟩
  calc t * r ≤ r⁻¹ * r := mul_le_mul_of_nonneg_right ht.2.le hr.le
    _ = 1 := inv_mul_cancel₀ hr.ne'

-- Proof sketch: Proposition 17.6 shows that a Gâteaux gradient `gradf` at `x` is a subgradient.
-- For any other `u ∈ ∂ f(x)` and any direction `y`, the points `x + t • y` stay in the effective
-- domain for small `t > 0`, so the subgradient inequality bounds `⟪y, u⟫` by the difference
-- quotients and hence by `⟪y, gradf⟫`. For `y = u - gradf` this gives
-- `⟪u - gradf, u - gradf⟫ ≤ 0`, hence `u = gradf`.
/-- Proposition 17.31 (1): at a point `x` in the core of the effective domain of a convex
`]-∞,+∞]`-valued function, if the finite real representative of `f` has Gâteaux derivative
`toDualMap ℝ H gradf` at `x`, then the subdifferential of `f` is the singleton `{gradf}`. The core
condition is needed because `EReal.toReal` sends `⊤` to `0`, so the derivative of the real
representative says nothing about directions that leave the effective domain. -/
theorem subdifferential_eq_singleton_of_hasGateauxDerivativeAt
    (hconv : ConvexOn f (effectiveDomain f))
    {x : H} (hx : x ∈ Set.core (effectiveDomain f)) (gradf : H)
    (hgrad :
      HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) (toDualMap ℝ H gradf) x) :
    (∂ f) x = ({gradf} : Set H) := by
  have hxdom : x ∈ effectiveDomain f := (Set.mem_core_iff.1 hx).1
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨gateauxGradient_mem_subdifferential f hconv hxdom gradf hgrad, fun u hu ↦ ?_⟩
  have hle : ∀ y : H, ⟪y, u⟫_ℝ ≤ ⟪gradf, y⟫_ℝ := by
    intro y
    refine ge_of_tendsto (hgrad.tendsto_directionalDifferenceQuotient y) ?_
    filter_upwards [eventually_add_smul_mem_effectiveDomain_of_mem_core f hconv hx y,
      self_mem_nhdsWithin] with t htdom ht
    have ht0 : 0 < t := ht
    -- The subgradient inequality at `x + t • y`, between finite values.
    have hsub : (⟪x + t • y - x, u⟫_ℝ : EReal) + (f x : EReal) ≤ (f (x + t • y) : EReal) :=
      (mem_subdifferential_iff f x u).1 hu (x + t • y)
    rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
      ← EReal.coe_toReal (mem_effectiveDomain_iff.1 hxdom).ne (f x).2.ne',
      ← EReal.coe_toReal (mem_effectiveDomain_iff.1 htdom).ne (f (x + t • y)).2.ne',
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
    rw [smul_eq_mul, one_div, le_inv_mul_iff₀ ht0]
    linarith
  have hself : ⟪u - gradf, u - gradf⟫_ℝ ≤ 0 := by
    have h := hle (u - gradf)
    rw [real_inner_comm] at h
    rw [inner_sub_left]
    linarith [real_inner_comm gradf (u - gradf), real_inner_comm u (u - gradf)]
  exact sub_eq_zero.1 (real_inner_self_nonpos.1 hself)

/-- Helper for Proposition 17 31: outside the core of the effective domain, the Gâteaux gradient of
the finite real representative can only be `0`. -/
private theorem gateauxGradient_eq_zero_of_not_mem_core
    {x : H} (hx : x ∈ effectiveDomain f) (hcore : x ∉ Set.core (effectiveDomain f)) (gradf : H)
    (hgrad :
      HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) (toDualMap ℝ H gradf) x) :
    gradf = 0 := by
  let C : ConvexCone ℝ H := ConvexCone.hull ℝ (effectiveDomain f - {x})
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ C := by
    by_contra hall
    exact hcore (Set.mem_core_iff.2
      ⟨hx, Set.eq_univ_of_forall fun y ↦ by_contra fun hy ↦ hall ⟨y, hy⟩⟩)
  -- In a direction outside the cone, the function is `⊤` at once, so its real representative is
  -- `0` there; a finite derivative then forces `f x = 0` and a zero derivative.
  have hzero : ∀ y ∉ C, ⟪gradf, y⟫_ℝ = 0 := by
    intro y hy
    have hout : ∀ t : ℝ, 0 < t → (f (x + t • y) : EReal).toReal = 0 := by
      intro t ht
      have hnot : x + t • y ∉ effectiveDomain f := fun hmem ↦
        hy ((ConvexCone.smul_mem_iff _ ht).1
          (ConvexCone.subset_hull ⟨x + t • y, hmem, x, rfl, add_sub_cancel_left _ _⟩))
      rw [mem_effectiveDomain_iff, not_lt, top_le_iff] at hnot
      rw [hnot, EReal.toReal_top]
    have hlim := hgrad.tendsto_directionalDifferenceQuotient y
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hvalue : (f x : EReal).toReal = 0 := by
      have hconst : Tendsto (fun _ : ℝ ↦ -(f x : EReal).toReal) (𝓝[>] (0 : ℝ))
          (𝓝 (0 * toDualMap ℝ H gradf y)) := by
        refine (hid.mul hlim).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
        rw [hout t ht, smul_eq_mul, zero_sub, one_div, mul_inv_cancel_left₀ ht0]
      have := tendsto_nhds_unique hconst tendsto_const_nhds
      linarith
    refine tendsto_nhds_unique (hlim.congr' ?_) tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hout t ht, hvalue, sub_zero, smul_zero]
  -- Any direction is a difference of two directions outside the cone, or the negative of one.
  have hall : ∀ y : H, ⟪gradf, y⟫_ℝ = 0 := by
    intro y
    by_cases hneg : -y ∈ C
    · have hsum : y₀ + y ∉ C := fun hmem ↦ hy₀ (by simpa using C.add_mem hmem hneg)
      have h := hzero _ hsum
      rwa [inner_add_right, hzero _ hy₀, zero_add] at h
    · have h := hzero _ hneg
      rwa [inner_neg_right, neg_eq_zero] at h
  exact inner_self_eq_zero.1 (hall gradf)

/-- At any point `x` of the effective domain, every subgradient equals the Gâteaux gradient `gradf`
of the finite real representative, unless `gradf = 0`. In contrast to Proposition 17.31 (1), no
core condition on `x` is needed. -/
theorem gateauxGradient_eq_or_eq_zero_of_mem_subdifferential
    (hconv : ConvexOn f (effectiveDomain f))
    {x : H} (hx : x ∈ effectiveDomain f) (gradf : H)
    (hgrad :
      HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) (toDualMap ℝ H gradf) x)
    {u : H} (hu : u ∈ (∂ f) x) : gradf = u ∨ gradf = 0 := by
  by_cases hcore : x ∈ Set.core (effectiveDomain f)
  · rw [subdifferential_eq_singleton_of_hasGateauxDerivativeAt f hconv hcore gradf hgrad] at hu
    exact Or.inl (Set.mem_singleton_iff.1 hu).symm
  · exact Or.inr (gateauxGradient_eq_zero_of_not_mem_core f hx hcore gradf hgrad)

variable [CompleteSpace H]

/-- Helper for Proposition 17 31: a singleton subdifferential at a continuity point forces every
directional derivative to agree with the corresponding inner product against that singleton
element. -/
private theorem forall_hasDirectionalDerivativeAt_toDualMap_of_subdifferential_eq_singleton
    (hconv : ConvexOn f (effectiveDomain f))
    {x u : H} (hxcont : x ∈ cont f) (hsub : (∂ f) x = ({u} : Set H)) :
    ∀ y : H, HasDirectionalDerivativeAt f x y ((((toDualMap ℝ H u) y : ℝ) : EReal)) := by
  intro y
  have hxeff : x ∈ effectiveDomain f := mem_effectiveDomain_of_mem_cont hxcont
  have hdir :
      HasDirectionalDerivativeAt f x y (f′(x; y)) :=
    hasDirectionalDerivativeAt_directionalDerivative f hconv hxeff y
  have hy_value : f′(x; y) = ((((toDualMap ℝ H u) y : ℝ) : EReal)) := by
    -- Theorem 17.18 turns the directional derivative into the support function of `{u}`.
    calc
      f′(x; y) = σ[(∂ f) x] y := by
        exact congrFun
          (directionalDerivative_eq_supportFunction_subdifferential_of_mem_cont
            f hconv hxcont) y
      _ = σ[{u}] y := by rw [hsub]
      _ = sSup ((fun v : H ↦ (⟪v, y⟫_ℝ : EReal)) '' ({u} : Set H)) := by
        rw [supportFunction_eq_sSup_image]
      _ = (⟪u, y⟫_ℝ : EReal) := by simp
      _ = ((((toDualMap ℝ H u) y : ℝ) : EReal)) := by
        simp [InnerProductSpace.toDualMap_apply_apply]
  -- Replace the canonical source directional derivative by the singleton formula.
  simpa [hy_value] using hdir

-- Proof sketch: Theorem 17.18 identifies the directional derivative at `x` with the support
-- function of the singleton subdifferential `{u}`, so `f'(x; y) = ⟪y, u⟫` for every direction
-- `y`. The characterization of Gâteaux differentiability by directional derivatives then gives the
-- derivative `toDualMap ℝ H u` at `x`.
/-- Proposition 17.31 (2): at a source continuity point of a convex `]-∞,+∞]`-valued function,
if the subdifferential at `x` is the singleton `{u}`, then the finite real representative of `f`
has Gâteaux derivative `toDualMap ℝ H u` at `x`. -/
theorem hasGateauxDerivativeAt_of_subdifferential_eq_singleton_of_continuousAtOnEffectiveDomain
    (hconv : ConvexOn f (effectiveDomain f))
    {x u : H} (hxcont : x ∈ cont f) (hsub : (∂ f) x = ({u} : Set H)) :
    HasGateauxDerivativeAt (fun z ↦ (f z : EReal).toReal) (toDualMap ℝ H u) x := by
  -- The singleton subdifferential gives the full directional-derivative family, which the local
  -- bridge upgrades back to the real Gâteaux derivative of the finite representative.
  exact
    hasGateauxDerivativeAt_toReal_of_forall_hasDirectionalDerivativeAt (f := f)
      (forall_hasDirectionalDerivativeAt_toDualMap_of_subdifferential_eq_singleton
        (f := f) hconv hxcont hsub)

end DifferentiabilityOfConvexFunctions

end ERealFunction
