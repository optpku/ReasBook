/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_2
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative
import Mathlib.Tactic.Recall

noncomputable section

open scoped Topology ClarkeDirectionalDerivative

section ClarkeDirectionalDerivative

variable {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E]

#check @_root_.wholeSpaceClarkePairDomain_eq_positiveTimes

#check @_root_.wholeSpaceClarkePair_tendsto_shift

/-- Helper for Chapter14 Lemma 14.1.1: rescaling the positive time variable by a positive scalar
preserves the normalized whole-space Clarke pair filter. -/
lemma wholeSpaceClarkePair_tendsto_rescale (x : E) {lam : ℝ} (h_lam : 0 < lam) :
    Filter.Tendsto
      (fun p : E × ℝ ↦ (p.1, lam * p.2))
      (nhdsWithin ((x : E), (0 : ℝ)) {p : E × ℝ | 0 < p.2})
      (nhdsWithin ((x : E), (0 : ℝ)) {p : E × ℝ | 0 < p.2}) := by
  -- The rescaling map is continuous, and positivity is preserved by multiplication with `lam > 0`.
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun p : E × ℝ ↦ (p.1, lam * p.2)) ?_ ?_
  · simpa using
      (by
        let l : Filter (E × ℝ) := nhdsWithin ((x : E), (0 : ℝ)) {p : E × ℝ | 0 < p.2}
        let g : E × ℝ → ℝ := fun p ↦ lam * p.2
        have hbase : Filter.Tendsto (fun p : E × ℝ ↦ p) l (nhds ((x : E), (0 : ℝ))) :=
          tendsto_nhds_of_tendsto_nhdsWithin Filter.tendsto_id
        have hfst : Filter.Tendsto (fun p : E × ℝ ↦ p.1) l (nhds (x : E)) :=
          continuous_fst.continuousAt.tendsto.comp hbase
        have hg : ContinuousAt g ((x : E), (0 : ℝ)) := by
          dsimp [g]
          exact (continuous_const.mul continuous_snd).continuousAt
        have hsnd : Filter.Tendsto g l (nhds (lam * 0)) := by
          have hsnd' : Filter.Tendsto (fun p : E × ℝ ↦ g p) l (nhds (g ((x : E), (0 : ℝ)))) :=
            hg.tendsto.comp hbase
          simpa [g] using hsnd'
        simpa [l] using Filter.Tendsto.prodMk_nhds hfst hsnd)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact mul_pos h_lam hp

/-- Helper for Chapter14 Lemma 14.1.1: the Clarke quotient in direction `d₁ + d₂` splits into the
shifted `d₁` quotient plus the `d₂` quotient, matching the source decomposition for (14.1.9). -/
lemma clarkeQuotient_add_eq_shifted_sum
    (f : E → ℝ) (d₁ d₂ : E) (p : E × ℝ) (hp : 0 < p.2) :
    (((f (p.1 + p.2 • (d₁ + d₂)) - f p.1) / p.2 : ℝ) : EReal) =
      (((f ((p.1 + p.2 • d₂) + p.2 • d₁) - f (p.1 + p.2 • d₂)) / p.2 : ℝ) : EReal) +
        (((f (p.1 + p.2 • d₂) - f p.1) / p.2 : ℝ) : EReal) := by
  have hp_ne : p.2 ≠ 0 := ne_of_gt hp
  have hdir : p.1 + p.2 • (d₁ + d₂) = (p.1 + p.2 • d₂) + p.2 • d₁ := by
    rw [smul_add, add_assoc, add_comm (p.2 • d₁), ← add_assoc]
  set a : ℝ := f ((p.1 + p.2 • d₂) + p.2 • d₁)
  set b : ℝ := f (p.1 + p.2 • d₂)
  set c : ℝ := f p.1
  -- Rewrite the numerator by adding and subtracting the shifted base value.
  have hsplit :
      (a - c) / p.2 = (a - b) / p.2 + (b - c) / p.2 := by
    -- Route correction: isolate the scalar denominator algebra before reintroducing the quotient.
    field_simp [hp_ne]
    ring
  exact_mod_cast
    (by
      simpa [a, b, c, hdir, smul_add, add_assoc, add_left_comm, add_comm] using hsplit : _)

/-- Helper for Chapter14 Lemma 14.1.1: on the positive-time Clarke-pair filter, the quotient in
direction `lam • d` is the positive scalar `lam` times the quotient with rescaled time
`(y, t) ↦ (y, lam * t)`. This is the source pointwise algebra behind positive homogeneity. -/
lemma clarkeQuotient_smul_eq_const_mul_rescaled
    (f : E → ℝ) (d : E) {lam : ℝ} (h_lam : 0 < lam) (p : E × ℝ) (hp : 0 < p.2) :
    (((f (p.1 + p.2 • (lam • d)) - f p.1) / p.2 : ℝ) : EReal) =
      (((lam : ℝ) : EReal) *
        ((((f (p.1 + (lam * p.2) • d) - f p.1) / (lam * p.2) : ℝ) : EReal))) := by
  have hp_ne : p.2 ≠ 0 := ne_of_gt hp
  have hlam_ne : lam ≠ 0 := ne_of_gt h_lam
  have hlamt_ne : lam * p.2 ≠ 0 := mul_ne_zero hlam_ne hp_ne
  have hsmul : p.2 • (lam • d) = (lam * p.2) • d := by
    simpa [mul_comm] using (smul_smul p.2 lam d)
  have hreal :
      ((f (p.1 + p.2 • (lam • d)) - f p.1) / p.2 : ℝ) =
        lam * (((f (p.1 + (lam * p.2) • d) - f p.1) / (lam * p.2) : ℝ)) := by
    -- The source route factors the positive scalar out before transporting the limsup.
    rw [hsmul]
    field_simp [hp_ne, hlamt_ne]
  exact_mod_cast hreal

#check @_root_.eventually_bounded_clarkeQuotient_of_locallyLipschitzAt

/-- Helper for Chapter14 Lemma 14.1.1: positive rescaling of the time variable preserves the
whole-space Clarke quotient limsup. This is the filter-transport bridge used in the `0 < lam`
branch of positive homogeneity. -/
lemma clarkeQuotient_limsup_rescale_eq
    (f : E → ℝ) (x d : E) (h_local : LocallyLipschitzAt f x) {lam : ℝ} (h_lam : 0 < lam) :
    let l : Filter (E × ℝ) := nhdsWithin ((x : E), (0 : ℝ)) {p : E × ℝ | 0 < p.2}
    let qr : E × ℝ → EReal :=
      fun p ↦ (((f (p.1 + (lam * p.2) • d) - f p.1) / (lam * p.2) : ℝ) : EReal)
    Filter.limsup qr l = fᵒ(x; d) := by
  let l : Filter (E × ℝ) := nhdsWithin ((x : E), (0 : ℝ)) {p : E × ℝ | 0 < p.2}
  let q : E × ℝ → EReal :=
    fun p ↦ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal)
  let qr : E × ℝ → EReal :=
    fun p ↦ (((f (p.1 + (lam * p.2) • d) - f p.1) / (lam * p.2) : ℝ) : EReal)
  let s : E × ℝ → E × ℝ := fun p ↦ (p.1, lam * p.2)
  let rinv : E × ℝ → E × ℝ := fun p ↦ (p.1, (1 / lam) * p.2)
  have hl_ne : l.NeBot := by
    rw [show l =
        nhdsWithin ((x : E), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d) by
          simp [l, wholeSpaceClarkePairDomain_eq_positiveTimes]]
    exact wholeSpaceClarkePairFilter_neBot x d
  letI := hl_ne
  obtain ⟨K, hupper, hlower⟩ :=
    by
      simpa [l, q] using
        eventually_bounded_clarkeQuotient_of_locallyLipschitzAt f x d h_local
  have hs : Filter.Tendsto s l l := by
    -- The source substitution `t ↦ lam * t` keeps us on the same positive-time filter.
    simpa [l, s] using wholeSpaceClarkePair_tendsto_rescale x h_lam
  have hq_bdd : l.IsBoundedUnder (· ≤ ·) q := ⟨(((K : ℝ) * ‖d‖ : ℝ) : EReal), hupper⟩
  have hs_lower :
      ∀ᶠ p in l, (((-((K : ℝ) * ‖d‖) : ℝ) : EReal) ≤ q (s p)) := by
    -- Pull the lower finite bound across the rescaling map once for the transport theorem.
    simpa [q, s] using hs.eventually hlower
  have hs_cobdd : (Filter.map s l).IsCoboundedUnder (· ≤ ·) q := by
    have hs_comp : l.IsCoboundedUnder (· ≤ ·) (q ∘ s) :=
      Filter.isCoboundedUnder_le_of_eventually_le l
        (by simpa [Function.comp] using hs_lower)
    simpa [Filter.IsCoboundedUnder, Function.comp, Filter.map_map, s] using hs_comp
  have hle : Filter.limsup qr l ≤ Filter.limsup q l := by
    have hqr_eq : qr = q ∘ s := by
      funext p
      rfl
    have htransport : Filter.limsup (q ∘ s) l ≤ Filter.limsup q l :=
      hs.limsup_comp_le_limsup (β := EReal) (u := q) (hvf := hs_cobdd) (hg := hq_bdd)
    rw [hqr_eq]
    exact htransport
  have hqr_upper :
      ∀ᶠ p in l, qr p ≤ (((K : ℝ) * ‖d‖ : ℝ) : EReal) := by
    -- The same rescaling also transfers the eventual upper finite bound to the rescaled quotient.
    simpa [qr, q, s] using hs.eventually hupper
  have hqr_lower :
      ∀ᶠ p in l, (((-((K : ℝ) * ‖d‖) : ℝ) : EReal) ≤ qr p) := by
    -- And it transfers the matching lower finite bound.
    simpa [qr, q, s] using hs.eventually hlower
  have hqr_bdd : l.IsBoundedUnder (· ≤ ·) qr := ⟨(((K : ℝ) * ‖d‖ : ℝ) : EReal), hqr_upper⟩
  have h_inv : 0 < 1 / lam := by positivity
  have hs_inv : Filter.Tendsto rinv l l := by
    -- Reapplying the same positive rescaling with `1 / lam` gives the reverse comparison.
    simpa [l, rinv] using wholeSpaceClarkePair_tendsto_rescale x h_inv
  have hs_inv_lower :
      ∀ᶠ p in l, (((-((K : ℝ) * ‖d‖) : ℝ) : EReal) ≤ qr (rinv p)) := by
    simpa [rinv] using hs_inv.eventually hqr_lower
  have hs_inv_cobdd : (Filter.map rinv l).IsCoboundedUnder (· ≤ ·) qr := by
    have hs_inv_comp : l.IsCoboundedUnder (· ≤ ·) (qr ∘ rinv) :=
      Filter.isCoboundedUnder_le_of_eventually_le l
        (by simpa [Function.comp] using hs_inv_lower)
    simpa [Filter.IsCoboundedUnder, Function.comp, Filter.map_map, rinv] using hs_inv_comp
  have hge : Filter.limsup q l ≤ Filter.limsup qr l := by
    have htransport : Filter.limsup (qr ∘ rinv) l ≤ Filter.limsup qr l :=
      hs_inv.limsup_comp_le_limsup (β := EReal) (u := qr)
        (hvf := hs_inv_cobdd) (hg := hqr_bdd)
    have hq_eq : q = qr ∘ rinv := by
      funext p
      dsimp [q, qr, rinv]
      have hlam_ne : lam ≠ 0 := ne_of_gt h_lam
      have hrescale : lam * ((1 / lam) * p.2) = p.2 := by
        field_simp [hlam_ne]
      rw [hrescale]
    rw [← hq_eq] at htransport
    exact htransport
  have hq_limsup : Filter.limsup q l = fᵒ(x; d) := by
    rw [clarkeDirectionalDeriv_eq_limsup]
    simp [l, q, wholeSpaceClarkePairDomain_eq_positiveTimes]
  calc
    Filter.limsup qr l = Filter.limsup q l := le_antisymm hle hge
    _ = fᵒ(x; d) := hq_limsup

#check @_root_.clarkeQuotient_limsup_shift_le

/-- Helper for Chapter14 Lemma 14.1.1: after the source substitution `u = y - t • d`, the
quotient in direction `-d` becomes the Clarke quotient of `-f` in direction `d` at the shifted
base point. -/
lemma clarkeQuotient_neg_eq_negf_after_shift
    (f : E → ℝ) (d : E) (p : E × ℝ) (_hp : 0 < p.2) :
    (((f (p.1 + p.2 • (-d)) - f p.1) / p.2 : ℝ) : EReal) =
      ((((fun y ↦ -f y) ((p.1 + p.2 • (-d)) + p.2 • d) -
          (fun y ↦ -f y) (p.1 + p.2 • (-d))) / p.2 : ℝ) : EReal) := by
  have hcancel : (p.1 + p.2 • (-d)) + p.2 • d = p.1 := by
    -- The shift by `-d` followed by the shift by `d` returns to the original base point.
    rw [smul_neg, add_assoc, neg_add_cancel, add_zero]
  have hreal :
      (f (p.1 + p.2 • (-d)) - f p.1) / p.2 =
        ((fun y ↦ -f y) ((p.1 + p.2 • (-d)) + p.2 • d) -
          (fun y ↦ -f y) (p.1 + p.2 • (-d))) / p.2 := by
    -- Once the numerator is rewritten, both sides are the same real quotient.
    rw [hcancel]
    ring
  exact_mod_cast hreal

/-
Domain sampling:
* primary domain: nonsmooth analysis via the Clarke generalized directional derivative
* inspected project owners:
  `clarkeDirectionalDeriv`, `LocallyLipschitzAt`, `clarkeDifferential`
* inspected ambient mathlib owners:
  `Filter.limsup`, `LipschitzOnWith`, `UpperSemicontinuousAt`
* core/canonical owner in this chapter: `clarkeDirectionalDeriv f x d` from
  `Definition_14_1_2`
* primitive owner data: a function `f`, a base point `x`, and a direction `d`
* derived API here: whole-space properties of the canonical owner, with no `Set.univ`
  specialization wrappers
-/

#check @_root_.LocallyLipschitzAt.neg
example {f : E → ℝ} {x : E}
    (h_local : LocallyLipschitzAt f x) :
    LocallyLipschitzAt (fun y ↦ -f y) x := by
  apply _root_.LocallyLipschitzAt.neg <;> assumption

variable (f : E → ℝ) (x : E)

#check @_root_.clarkeDirectionalDerivative_posHomogeneous

#check @_root_.clarkeDirectionalDerivative_subadditive

#check @_root_.clarkeQuotient_le_add_norm_sub_of_closedBallLipschitz

#check @_root_.clarkeDirectionalDerivative_abs_le

#check @_root_.clarkeDirectionalDerivative_lipschitz

#check @_root_.clarkeQuotient_eventually_le_of_lt_bound

#check @_root_.clarkeWitness_points_mem_closedBall_of_nearby_pair

/-- Helper for Chapter14 Lemma 14.1.1: a fixed closed-ball Lipschitz witness around `x` turns any
strict real cutoff for `fᵒ(x; d)` into an eventual strict real cutoff for nearby
`fᵒ(x'; d')`. The proof keeps the source structure: freeze the `d`-quotient below an
intermediate level `c`, then compare nearby quotients on the same positive-time witness. -/
lemma clarkeDirectionalDerivative_eventually_lt_coe_of_closedBallLipschitz
    (f : E → ℝ) (x d : E) {eps b : ℝ} (hε : 0 < eps) (K : NNReal)
    (hK : LipschitzOnWith K f (Metric.closedBall x eps))
    (hb : fᵒ(x; d) < ((b : ℝ) : EReal)) :
    ∀ᶠ p' in 𝓝 (x, d), fᵒ(p'.1; p'.2) < ((b : ℝ) : EReal) := by
  obtain ⟨c, hc_left, hc_right⟩ := EReal.lt_iff_exists_real_btwn.mp hb
  obtain ⟨ρq, hρq, hρq_bound⟩ :=
    clarkeQuotient_eventually_le_of_lt_bound (f := f) (x := x) (d := d) hc_left
  obtain ⟨ρg, hρg, hgeom⟩ :=
    clarkeWitness_points_mem_closedBall_of_nearby_pair (x := x) (d := d) hε
  have hcb : c < b := by
    simpa using hc_right
  let ρe : ℝ := (b - c) / ((K : ℝ) + 1)
  have hρe_pos : 0 < ρe := by
    -- Keep one explicit margin for the perturbation term `K * ‖d' - d‖`.
    dsimp [ρe]
    exact div_pos (sub_pos.mpr hcb) (by positivity)
  let ρ : ℝ := min ρg (min (ρq / 2) ρe)
  have hρ_pos : 0 < ρ := by
    -- The final neighborhood must fit both the geometric ball and the fixed quotient cutoff ball.
    dsimp [ρ]
    exact lt_min hρg (lt_min (by linarith) hρe_pos)
  have hρ_le_g : ρ ≤ ρg := by
    dsimp [ρ]
    exact min_le_left _ _
  have hρ_le_half : ρ ≤ ρq / 2 := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_le_e : ρ ≤ ρe := by
    dsimp [ρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hnear :
      ∀ {x' d' : E}, (x', d') ∈ Metric.closedBall (x, d) ρ →
        fᵒ(x'; d') < ((b : ℝ) : EReal) := by
    intro x' d' hx'd'
    have hx_pair : dist x' x ≤ ρ ∧ dist d' d ≤ ρ := by
      simpa [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] using hx'd'
    have herror_real :
        (K : ℝ) * ‖d' - d‖ < b - c := by
      -- Route correction: bound the perturbation term by a fixed radius, rather than searching
      -- for a witness after the limsup step.
      have hρe_eq : ((K : ℝ) + 1) * ρe = b - c := by
        have hden_ne : (K : ℝ) + 1 ≠ 0 := by positivity
        dsimp [ρe]
        field_simp [hden_ne]
      have hρe_lt : (K : ℝ) * ρe < b - c := by
        calc
          (K : ℝ) * ρe < ((K : ℝ) + 1) * ρe := by
            exact mul_lt_mul_of_pos_right (by linarith) hρe_pos
          _ = b - c := hρe_eq
      calc
        (K : ℝ) * ‖d' - d‖ = (K : ℝ) * dist d' d := by rw [dist_eq_norm]
        _ ≤ (K : ℝ) * ρ := mul_le_mul_of_nonneg_left hx_pair.2 K.2
        _ ≤ (K : ℝ) * ρe := mul_le_mul_of_nonneg_left hρ_le_e K.2
        _ < b - c := hρe_lt
    have hbound_lt :
        (((c + (K : ℝ) * ‖d' - d‖ : ℝ)) : EReal) < ((b : ℝ) : EReal) := by
      have hsum_lt : c + (K : ℝ) * ‖d' - d‖ < b := by
        linarith
      exact_mod_cast hsum_lt
    let a : E × ℝ := ((x' : E), (0 : ℝ))
    let l' : Filter (E × ℝ) := nhdsWithin a {p : E × ℝ | 0 < p.2}
    let q' : E × ℝ → EReal :=
      fun p ↦ (((f (p.1 + p.2 • d') - f p.1) / p.2 : ℝ) : EReal)
    have hq'_event :
        ∀ᶠ p in l', q' p ≤ (((c + (K : ℝ) * ‖d' - d‖ : ℝ)) : EReal) := by
      -- On one common small witness ball, compare the nearby `d'`-quotient to the frozen
      -- `d`-quotient on the same positive-time pair.
      filter_upwards
          [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds a hρ_pos), self_mem_nhdsWithin] with
          p hp_ball hp_pos
      have hx'd'_g : (x', d') ∈ Metric.closedBall (x, d) ρg := by
        have hx'd'_dist : dist (x', d') (x, d) ≤ ρ := by
          simpa [Metric.mem_closedBall] using hx'd'
        simpa [Metric.mem_closedBall] using le_trans hx'd'_dist hρ_le_g
      have hp_ball_g : p ∈ Metric.closedBall ((x' : E), (0 : ℝ)) ρg := by
        have hp_ball_dist : dist p ((x' : E), (0 : ℝ)) ≤ ρ := by
          simpa [Metric.mem_closedBall, a] using hp_ball
        simpa [Metric.mem_closedBall] using le_trans hp_ball_dist hρ_le_g
      obtain ⟨hy, hyd, hyd'⟩ := hgeom hx'd'_g hp_ball_g hp_pos
      have hp_pair : dist p.1 x' ≤ ρ ∧ dist p.2 0 ≤ ρ := by
        simpa [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, a] using hp_ball
      have hp_fixed : p ∈ Metric.closedBall ((x : E), (0 : ℝ)) ρq := by
        -- The same witness ball around `(x', 0)` sits inside the frozen quotient ball around
        -- `(x, 0)` once `(x', d')` is close enough to `(x, d)`.
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
        constructor
        · calc
            dist p.1 x ≤ dist p.1 x' + dist x' x := dist_triangle _ _ _
            _ ≤ ρ + ρ := add_le_add hp_pair.1 hx_pair.1
            _ = 2 * ρ := by ring
            _ ≤ ρq := by linarith
        · calc
            dist p.2 0 ≤ ρ := hp_pair.2
            _ ≤ ρq / 2 := hρ_le_half
            _ ≤ ρq := by linarith
      have hcompare :=
        clarkeQuotient_le_add_norm_sub_of_closedBallLipschitz
          (f := f) (x := x) (y := p.1) (d := d) (d' := d') (t := p.2) (eps := eps)
          hp_pos K hK hy hyd hyd'
      have hqd_le :
          (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal) ≤ (c : EReal) :=
        hρq_bound hp_fixed hp_pos
      calc
        q' p ≤ (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal) +
            ((((K : ℝ) * ‖d' - d‖ : ℝ)) : EReal) := by
          simpa [q'] using hcompare
        _ ≤ (c : EReal) + ((((K : ℝ) * ‖d' - d‖ : ℝ)) : EReal) := by
          exact add_le_add hqd_le le_rfl
        _ = (((c + (K : ℝ) * ‖d' - d‖ : ℝ)) : EReal) := by
          simp
    have hq'_limsup : fᵒ(x'; d') = Filter.limsup q' l' := by
      rw [clarkeDirectionalDeriv_eq_limsup]
      simp [a, l', q', wholeSpaceClarkePairDomain_eq_positiveTimes]
    have hl'_ne : l'.NeBot := by
      simpa [a, l', wholeSpaceClarkePairDomain_eq_positiveTimes] using
        wholeSpaceClarkePairFilter_neBot x' d'
    letI := hl'_ne
    have hq'_cobdd : l'.IsCoboundedUnder (· ≤ ·) q' := by
      exact Filter.isCoboundedUnder_le_of_le l' (f := q') (x := (⊥ : EReal)) fun _ ↦ by simp
    calc
      fᵒ(x'; d') = Filter.limsup q' l' := hq'_limsup
      _ ≤ (((c + (K : ℝ) * ‖d' - d‖ : ℝ)) : EReal) := by
        exact Filter.limsup_le_of_le
          (f := l') (u := q') (a := (((c + (K : ℝ) * ‖d' - d‖ : ℝ)) : EReal))
          (hf := hq'_cobdd) hq'_event
      _ < ((b : ℝ) : EReal) := hbound_lt
  filter_upwards [Metric.closedBall_mem_nhds (x, d) hρ_pos] with p' hp'
  exact hnear hp'

#check @_root_.clarkeDirectionalDerivative_upperSemicontinuousAt

#check @_root_.clarkeDirectionalDerivative_neg_direction

end ClarkeDirectionalDerivative
