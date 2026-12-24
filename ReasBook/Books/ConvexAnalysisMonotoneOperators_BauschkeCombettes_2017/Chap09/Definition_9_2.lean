/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Definition_1_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_18

open Filter

universe u

namespace ERealFunction

variable {H : Type u}

/-- Convexity of an extended-real-valued function on a real module: Jensen's inequality holds for
all points of the domain `dom f` and all weights in `]0,1[`. By Proposition 8.4 this is the
textbook notion (convexity of the epigraph). No condition is imposed at points where `f = +∞`,
because there Lean's `⊤ + ⊥ = ⊥` differs from the textbook convention `+∞ + (-∞) = +∞`. -/
def IsConvex [AddCommMonoid H] [Module ℝ H] (f : H → EReal) : Prop :=
  ∀ ⦃x : H⦄, x ∈ dom f → ∀ ⦃y : H⦄, y ∈ dom f → ∀ ⦃a : ℝ⦄, 0 < a → a < 1 →
    f (a • x + (1 - a) • y) ≤ (a : EReal) * f x + (1 - a : EReal) * f y

/-- A positive real multiple of an extended real is `+∞` only if the extended real is. -/
private theorem coe_mul_lt_top {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x < ⊤) :
    (c : EReal) * x < ⊤ := by
  induction x with
  | bot => rw [EReal.coe_mul_bot_of_pos hc]; exact bot_lt_top
  | top => exact absurd hx (lt_irrefl _)
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_lt_top _

/-- A positive real multiple of an extended real different from `-∞` is different from `-∞`. -/
private theorem coe_mul_ne_bot {c : ℝ} (hc : 0 < c) {x : EReal} (hx : x ≠ ⊥) :
    (c : EReal) * x ≠ ⊥ := by
  induction x with
  | bot => exact absurd rfl hx
  | top => rw [EReal.coe_mul_top_of_pos hc]; exact top_ne_bot
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _

/-- The weight `1 - a` computed in `EReal` is the coercion of the real number `1 - a`. -/
private theorem one_sub_coe (a : ℝ) : (1 : EReal) - (a : EReal) = ((1 - a : ℝ) : EReal) := by
  rw [EReal.coe_sub, EReal.coe_one]

/-- Jensen's inequality at all points and for all weights in `[0,1]` implies convexity. -/
theorem IsConvex.of_forall [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hf : ∀ ⦃x y : H⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ 1 →
      f (a • x + (1 - a) • y) ≤ (a : EReal) * f x + (1 - a : EReal) * f y) :
    IsConvex f :=
  fun _ _ _ _ _ ha0 ha1 ↦ hf ha0.le ha1.le

/-- If a convex function never takes the value `-∞`, then Jensen's inequality holds at all points
and for all weights in `[0,1]`, also with Lean's addition on `EReal`. -/
theorem IsConvex.jensen_of_ne_bot [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hf : IsConvex f) (hbot : ∀ x, f x ≠ ⊥) ⦃x y : H⦄ ⦃a : ℝ⦄ (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    f (a • x + (1 - a) • y) ≤ (a : EReal) * f x + (1 - a : EReal) * f y := by
  rcases ha0.eq_or_lt with rfl | ha0
  · simp
  rcases ha1.eq_or_lt with rfl | ha1
  · rw [one_sub_coe]
    simp
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  rw [one_sub_coe]
  by_cases hx : f x = ⊤
  · rw [hx, EReal.coe_mul_top_of_pos ha0, EReal.top_add_of_ne_bot (coe_mul_ne_bot hb (hbot y))]
    exact le_top
  by_cases hy : f y = ⊤
  · rw [hy, EReal.coe_mul_top_of_pos hb, EReal.add_top_of_ne_bot (coe_mul_ne_bot ha0 (hbot x))]
    exact le_top
  rw [← one_sub_coe]
  exact hf (lt_top_iff_ne_top.mpr hx) (lt_top_iff_ne_top.mpr hy) ha0 ha1

/-- The domain of a convex function is convex. -/
theorem IsConvex.convex_dom [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hf : IsConvex f) : Convex ℝ (dom f) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  refine lt_of_le_of_lt (hf hx hy ha (by linarith)) ?_
  rw [one_sub_coe]
  exact EReal.add_lt_top (coe_mul_lt_top ha hx).ne (coe_mul_lt_top hb hy).ne

/-- Definition 9.2: `gamma H` is the textbook class `Γ(ℋ)` of extended-real-valued functions on a
real sequential topological module that are convex and lower semicontinuous. -/
def gamma (H : Type u) [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H] :
    Set (H → EReal) :=
  {f | IsConvex f ∧ LowerSemicontinuous f}

notation "Γ(" H ")" => gamma H

/-- Membership in `Γ(H)` means Jensen convexity and lower semicontinuity. -/
-- Proof sketch: unfold `gamma`.
theorem mem_gamma_iff [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    (f : H → EReal) :
    f ∈ Γ(H) ↔ IsConvex f ∧ LowerSemicontinuous f := by
  -- Unfold `gamma` so that membership is exactly the pair of textbook conditions.
  rfl

/-- The Chapter 9 convexity predicate gives convexity on the domain in mathlib's `ConvexOn`
API. -/
theorem IsConvex.convexOn_dom [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hf : IsConvex f) :
    ConvexOn ℝ (dom f) f := by
  refine ⟨hf.convex_dom, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | ha
  · simp [EReal.real_smul_def]
  rcases hb.eq_or_lt with hb | hb
  · obtain rfl : a = 1 := by linarith
    simp [EReal.real_smul_def]
  · simpa [EReal.real_smul_def] using hf hx hy ha (by linarith)

/-- A convex function that never takes the value `-∞` is convex on the whole space in mathlib's
`ConvexOn` API. -/
theorem IsConvex.convexOn_univ [AddCommMonoid H] [Module ℝ H] {f : H → EReal}
    (hf : IsConvex f) (hbot : ∀ x, f x ≠ ⊥) :
    ConvexOn ℝ (Set.univ : Set H) f := by
  constructor
  · exact convex_univ
  · intro x _ y _ a b ha hb hab
    have ha1 : a ≤ 1 := by
      linarith
    have hb_eq : b = 1 - a := by
      linarith
    subst b
    simpa [EReal.real_smul_def] using hf.jensen_of_ne_bot hbot (x := x) (y := y) ha ha1

/-- Multiplying a member of `Γ(ℋ)` by a nonnegative real scalar again yields a member of
`Γ(ℋ)`. -/
theorem const_mul_mem_gamma_of_nonneg
    [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    {f : H → EReal} (hf : f ∈ Γ(H)) {a : ℝ} (ha : 0 ≤ a) :
    (fun x ↦ (a : EReal) * f x) ∈ Γ(H) := by
  rw [mem_gamma_iff] at hf ⊢
  rcases hf with ⟨hf_convex, hf_lsc⟩
  refine ⟨?_, ?_⟩
  · rcases ha.eq_or_lt with rfl | ha_pos
    · intro x _ y _ b _ _
      simp
    have hdom : ∀ {z : H}, z ∈ dom (fun x ↦ (a : EReal) * f x) → z ∈ dom f := by
      intro z hz
      rw [mem_dom_iff_ne_top] at hz ⊢
      intro htop
      exact hz (by simp [htop, EReal.coe_mul_top_of_pos ha_pos])
    intro x hx y hy b hb0 hb1
    calc
      (a : EReal) * f (b • x + (1 - b) • y) ≤
          (a : EReal) * ((b : EReal) * f x + (1 - b : EReal) * f y) := by
            exact mul_le_mul_of_nonneg_left (hf_convex (hdom hx) (hdom hy) hb0 hb1)
              (by exact_mod_cast ha)
      _ = (b : EReal) * ((a : EReal) * f x) + (1 - b : EReal) * ((a : EReal) * f y) := by
            rw [EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast ha) (EReal.coe_ne_top a)]
            congr 1 <;> ac_rfl
  · rw [lowerSemicontinuous_iff_le_liminf]
    intro x
    have haE : (0 : EReal) ≤ (a : EReal) := by
      exact_mod_cast ha
    calc
      (a : EReal) * f x ≤ (a : EReal) * Filter.liminf f (nhds x) :=
        (monotone_mul_left_of_nonneg haE) (hf_lsc.le_liminf x)
      _ = Filter.liminf (fun y ↦ (a : EReal) * f y) (nhds x) := by
        symm
        exact EReal.liminf_const_mul_of_nonneg_of_ne_top haE (EReal.coe_ne_top a)

/-- Helper for Definition 9.2: on a sequential space, lower semicontinuity is equivalent to the
sequential liminf inequality along convergent sequences. -/
-- Proof sketch: compare the neighborhood liminf with the sequence liminf in one direction, and
-- recover lower semicontinuity from sequentially closed sublevel sets in the other direction.
theorem lowerSemicontinuous_iff_seq_tendsto_le_liminf [TopologicalSpace H] [SequentialSpace H]
    (f : H → EReal) :
    LowerSemicontinuous f ↔
      ∀ ⦃x : H⦄ ⦃u : ℕ → H⦄,
        Tendsto u atTop (nhds x) → f x ≤ liminf (f ∘ u) atTop := by
  constructor
  · intro hf x u hu
    -- Compare the ambient neighborhood filter with the sequence filter induced by `u`.
    calc
      f x ≤ liminf f (nhds x) := hf.le_liminf x
      _ ≤ liminf f (Filter.map u atTop) := Filter.liminf_le_liminf_of_le hu
      _ = liminf (f ∘ u) atTop := by rw [Filter.liminf_comp]
  · intro hseq
    -- Prove lower semicontinuity through closed sublevel sets.
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    apply IsSeqClosed.isClosed
    intro u x hu hx
    -- The sequence criterion controls the limit from below.
    have h_liminf : f x ≤ liminf (f ∘ u) atTop := hseq hx
    -- The pointwise bound along the sequence forces the liminf below the same level.
    have h_le_y : liminf (f ∘ u) atTop ≤ y := by
      refine Filter.liminf_le_of_le ?_ ?_
      · exact by isBoundedDefault
      · intro b hb
        let ⟨n, hbn, hun⟩ := (hb.and (Eventually.of_forall hu)).exists
        exact hbn.trans hun
    exact h_liminf.trans h_le_y

/-- Membership in `Γ(H)` is equivalent to Jensen convexity together with the sequential liminf
criterion for lower semicontinuity. -/
-- Proof sketch: combine `mem_gamma_iff` with
-- the sequential characterization of lower semicontinuity on sequential spaces.
theorem mem_gamma_iff_seq_tendsto_le_liminf
    [TopologicalSpace H] [SequentialSpace H] [AddCommMonoid H] [Module ℝ H]
    (f : H → EReal) :
    f ∈ Γ(H) ↔
      IsConvex f ∧
        ∀ ⦃x : H⦄ ⦃u : ℕ → H⦄,
          Tendsto u atTop (nhds x) → f x ≤ liminf (f ∘ u) atTop := by
  -- Unfold `gamma`, then replace lower semicontinuity by the sequential criterion.
  rw [mem_gamma_iff, lowerSemicontinuous_iff_seq_tendsto_le_liminf]

end ERealFunction
