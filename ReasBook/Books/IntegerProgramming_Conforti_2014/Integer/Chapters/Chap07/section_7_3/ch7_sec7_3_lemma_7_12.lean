/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_3.ch7_sec7_3_lemma_7_12.Geometry
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_3.ch7_sec7_3_theorem_7_9

section Lemma712

open Set

/-
Domain sampling for this lemma:
* primary domain: single-coordinate slices of the Section 7.3 single-node flow set
* core/canonical owner: `single_node_flow_set` from Theorem 7.9
* source-facing bridge kept here: the one-step set `T^i` and the validity/tight-point language
  for the source inequality `(7.18)`
-/

/-- The single-coordinate set `T^i` from `(7.17)`, viewed canonically as the `Fin 1`
specialization of the single-node flow set. -/
def one_step_flow_set (a_i : ℝ) : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  single_node_flow_set (fun _ ↦ a_i) (max a_i 0)

/-- Membership in `one_step_flow_set a_i` is exactly the textbook condition
`x_i ∈ {0,1}` and `0 ≤ y_i ≤ a_i x_i`. -/
theorem mem_one_step_flow_set_iff
    {a_i : ℝ} {p : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    p ∈ one_step_flow_set a_i ↔
      (p.1 0 = 0 ∨ p.1 0 = 1) ∧
        0 ≤ p.2 0 ∧
          p.2 0 ≤ a_i * p.1 0 := by
  constructor
  · intro hp
    rcases (mem_single_node_flow_set_iff (fun _ ↦ a_i) (max a_i 0) p).mp hp with
      ⟨hx, hy_nonneg, _, hy_le⟩
    simpa using ⟨hx 0, hy_nonneg 0, hy_le 0⟩
  · rintro ⟨hx, hy_nonneg, hy_le⟩
    refine (mem_single_node_flow_set_iff (fun _ ↦ a_i) (max a_i 0) p).mpr ?_
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      simpa using hx
    · intro j
      fin_cases j
      simpa using hy_nonneg
    · rcases hx with hx | hx
      · rw [hx] at hy_le
        have hy_le_zero : p.2 0 ≤ 0 := by
          simpa using hy_le
        have hzero : p.2 0 = 0 := le_antisymm hy_le_zero hy_nonneg
        simp [hzero]
      · rw [hx] at hy_le
        have hy_le_ai : p.2 0 ≤ a_i := by
          simpa using hy_le
        simpa using hy_le_ai.trans (le_max_left a_i 0)
    · intro j
      fin_cases j
      simpa using hy_le

/-- The source inequality `(7.18)` is valid on `T^i`. -/
def one_step_lifting_valid
    (a_i : ℝ) (f_i : ℝ → ℝ) (α_i β_i : ℝ) : Prop :=
  ∀ ⦃p : (Fin 1 → ℝ) × (Fin 1 → ℝ)⦄,
    p ∈ one_step_flow_set a_i →
      α_i * p.2 0 + β_i * p.1 0 ≤ f_i (p.2 0)

/-- Expanding `one_step_lifting_valid a_i f_i α_i β_i` recovers validity of `(7.18)` on
`T^i`. -/
theorem one_step_lifting_valid_iff
    {a_i : ℝ} {f_i : ℝ → ℝ} {α_i β_i : ℝ} :
    one_step_lifting_valid a_i f_i α_i β_i ↔
      ∀ ⦃p : (Fin 1 → ℝ) × (Fin 1 → ℝ)⦄,
        p ∈ one_step_flow_set a_i →
          α_i * p.2 0 + β_i * p.1 0 ≤ f_i (p.2 0) :=
  Iff.rfl

/-- A point `y_i ∈ [0, a_i]` where the affine minorant from `(7.18)` is tight against `f_i`. -/
def one_step_lifting_tight_point
    (a_i : ℝ) (f_i : ℝ → ℝ) (α_i β_i : ℝ) (y_i : ℝ) : Prop :=
  y_i ∈ Icc (0 : ℝ) a_i ∧ α_i * y_i + β_i = f_i y_i

/-- Lemma 7.12 (1). Assuming only `0 ≤ f_i(0)`, validity of `(7.18)` on `T^i` is equivalent to
the interval condition `α_i y_i + β_i ≤ f_i(y_i)` for all `y_i ∈ [0, a_i]`. -/
theorem lemma_7_12_valid_iff_interval_condition
    {a_i : ℝ} {f_i : ℝ → ℝ} {α_i β_i : ℝ}
    (hf_i_zero_nonneg : 0 ≤ f_i 0) :
    one_step_lifting_valid a_i f_i α_i β_i ↔
      ∀ y_i ∈ Icc (0 : ℝ) a_i, α_i * y_i + β_i ≤ f_i y_i := by
  constructor
  · intro hvalid y_i hy_i
    let p : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, fun _ ↦ y_i)
    have hp : p ∈ one_step_flow_set a_i := by
      rw [mem_one_step_flow_set_iff]
      change ((1 : ℝ) = 0 ∨ (1 : ℝ) = 1) ∧ 0 ≤ y_i ∧ y_i ≤ a_i * 1
      refine ⟨Or.inr rfl, hy_i.1, ?_⟩
      simpa using hy_i.2
    simpa [p] using hvalid hp
  · intro hinterval p hp
    rcases (mem_one_step_flow_set_iff.mp hp) with ⟨hx, hy_nonneg, hy_le⟩
    rcases hx with hx | hx
    · rw [hx] at hy_le
      have hy_le_zero : p.2 0 ≤ 0 := by
        simpa using hy_le
      have hy_zero : p.2 0 = 0 := le_antisymm hy_le_zero hy_nonneg
      rw [hx, hy_zero]
      simpa using hf_i_zero_nonneg
    · rw [hx] at hy_le
      rw [hx]
      simpa using hinterval (p.2 0) ⟨hy_nonneg, by simpa using hy_le⟩

/-- Lemma 7.12 (2). The additional source side condition in the facet criterion for `(7.18)` is
exactly the existence of two distinct points of `[0, a_i]` where the affine minorant is tight
against `f_i`. -/
theorem lemma_7_12_two_distinct_tight_points_iff
    {a_i : ℝ} {f_i : ℝ → ℝ} {α_i β_i : ℝ} :
    (∃ y_i' y_i'',
        y_i' ≠ y_i'' ∧
          one_step_lifting_tight_point a_i f_i α_i β_i y_i' ∧
            one_step_lifting_tight_point a_i f_i α_i β_i y_i'') ↔
      ∃ y_i' ∈ Icc (0 : ℝ) a_i,
        ∃ y_i'' ∈ Icc (0 : ℝ) a_i,
          y_i' ≠ y_i'' ∧
            α_i * y_i' + β_i = f_i y_i' ∧
              α_i * y_i'' + β_i = f_i y_i'' := by
  constructor
  · rintro ⟨y_i', y_i'', hne, ⟨hy_i', hEq_i'⟩, ⟨hy_i'', hEq_i''⟩⟩
    exact ⟨y_i', hy_i', y_i'', hy_i'', hne, hEq_i', hEq_i''⟩
  · rintro ⟨y_i', hy_i', y_i'', hy_i'', hne, hEq_i', hEq_i''⟩
    exact ⟨y_i', y_i'', hne, ⟨hy_i', hEq_i'⟩, ⟨hy_i'', hEq_i''⟩⟩

end Lemma712

namespace Lift712
noncomputable section
open Set
variable {n : ℕ} (a : Fin n → ℝ) (b c : ℝ)
abbrev Old (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The old coordinates include the cover and all earlier lifts. The final
two coordinates are the new binary variable x and its flow y. -/
def step : Set (Old n × Pair) :=
  {p | p.1 ∈ single_node_flow_set a (b - p.2.2) ∧
    (p.2 = 0 ∨ p.2.1 = 1 ∧ p.2.2 ∈ Icc 0 c)}

variable (L : Old n →ₗ[ℝ] ℝ) (d α β : ℝ)
def lifted : (Old n × Pair) →ₗ[ℝ] ℝ :=
  L.comp (LinearMap.fst ℝ _ _) + α • line 0 + β • coord

@[simp] theorem lifted_apply (p : Old n × Pair) :
    lifted L α β p = L p.1 + α * p.2.2 + β * p.2.1 := by simp [lifted,line,coord]

/-- Formula (7.19), after moving the constant terms of (7.17) to the RHS d. -/
def residual (z : ℝ) := d - sSup (L '' single_node_flow_set a (b-z))

theorem zero_old {u : ℝ} (hu : 0 ≤ u) : (0 : Old n) ∈ single_node_flow_set a u := by
  simp [single_node_flow_set,hu]

theorem compact_old (ha : ∀ j, 0 ≤ a j) : IsCompact (single_node_flow_set a b) := by
  have hc : IsClosed (single_node_flow_set a b) := by
    unfold single_node_flow_set
    simp only [setOf_and,setOf_forall,setOf_or]
    refine IsClosed.inter (isClosed_iInter fun j => IsClosed.union ?_ ?_)
      (IsClosed.inter (isClosed_iInter fun j => ?_)
        (IsClosed.inter ?_ (isClosed_iInter fun j => ?_)))
    all_goals first | apply isClosed_eq | apply isClosed_le
    all_goals fun_prop
  apply (isCompact_Icc (a := (0 : Old n)) (b := ((1 : Fin n → ℝ), a))).of_isClosed_subset hc
  intro p hp
  refine ⟨⟨?_,hp.2.1⟩,⟨?_,?_⟩⟩
  · intro i; rcases hp.1 i with h|h <;> simp [h]
  · intro i; rcases hp.1 i with h|h <;> simp [h]
  · intro i; apply (hp.2.2.2 i).trans
    rcases hp.1 i with h|h <;> simp [h,ha i]

theorem optimum (ha : ∀ j, 0 ≤ a j) {z : ℝ} (hz : z ≤ b) :
    ∃ p ∈ single_node_flow_set a (b-z), L p = d - residual a b L d z ∧
      ∀ q ∈ single_node_flow_set a (b-z), L q ≤ L p := by
  obtain ⟨x,hx,hm⟩ := (compact_old a (b-z) ha).exists_isMaxOn
    ⟨0,zero_old a (sub_nonneg.mpr hz)⟩ L.continuous_of_finiteDimensional.continuousOn
  have hg : IsGreatest (L '' single_node_flow_set a (b-z)) (L x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨y,hy,rfl⟩; exact hm hy⟩
  exact ⟨x,hx,by rw [residual,hg.csSup_eq]; ring, fun _ h => hm h⟩

theorem valid_iff (ha : ∀ j, 0 ≤ a j) (hcb : c ≤ b)
    (h0 : ∀ x ∈ convexHull ℝ (single_node_flow_set a b), L x ≤ d) :
    (∀ p ∈ convexHull ℝ (step a b c), lifted L α β p ≤ d) ↔
      ∀ z ∈ Icc (0:ℝ) c, α*z + β ≤ residual a b L d z := by
  constructor
  · intro h z hz
    obtain ⟨x,hx,he,_⟩ := optimum a b L d ha (hz.2.trans hcb)
    have H := h (x,1,z) (subset_convexHull ℝ _ ⟨hx,Or.inr ⟨rfl,hz⟩⟩)
    simp only [lifted_apply,mul_one] at H
    linarith
  · intro h p hp
    suffices hv : ∀ p ∈ step a b c, lifted L α β p ≤ d from
      (SaturatedFlow.hull_tight _ _ _ hv p hp).1
    rintro ⟨x,r,z⟩ ⟨hx,hr⟩
    change x ∈ single_node_flow_set a (b-z) at hx
    simp only [lifted_apply]
    rcases hr with he|⟨he,hz⟩
    · change (r,z) = (0,0) at he
      simp only [Prod.mk.injEq] at he
      rw [he.2,sub_zero] at hx
      simpa [he.1,he.2] using h0 x (subset_convexHull ℝ _ hx)
    · change r = 1 at he
      change z ∈ Icc 0 c at hz
      obtain ⟨y,_,hy,hm⟩ := optimum a b L d ha (hz.2.trans hcb)
      rw [he,mul_one]
      linarith [hm x hx,h z hz]

/-- Lemma 7.12, facet direction in both senses. Each tight value is attained
by an optimizer in the old flow set. -/
theorem facet_iff (ha : ∀ j, 0 ≤ a j) (hc : 0 < c) (hcb : c ≤ b)
    (h0 : ∀ x ∈ convexHull ℝ (single_node_flow_set a b), L x ≤ d)
    (hf : IsFacetOf (convexHull ℝ (single_node_flow_set a b))
      (slice (convexHull ℝ (single_node_flow_set a b)) L d)) :
    let P := convexHull ℝ (step a b c)
    let H := lifted L α β
    ((∀ p ∈ P, H p ≤ d) ∧ IsFacetOf P (slice P H d)) ↔
      ((∀ p ∈ P, H p ≤ d) ∧ ∃ r s : ℝ, r ≠ s ∧
        one_step_lifting_tight_point c (residual a b L d) α β r ∧
        one_step_lifting_tight_point c (residual a b L d) α β s) := by
  intro P H
  refine and_congr_right fun hv => ?_
  have hb : base (convexHull ℝ (single_node_flow_set a b)) ⊆ P := by
    unfold base
    rw [LinearMap.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨by simpa using hx,Or.inl rfl⟩
  have hp : ∀ x ∈ P, x.1 ∈ convexHull ℝ (single_node_flow_set a b) := by
    intro x hx
    have h : (LinearMap.fst ℝ (Old n) Pair) '' P ⊆ convexHull ℝ (single_node_flow_set a b) := by
      unfold P
      rw [LinearMap.image_convexHull]
      apply convexHull_mono
      rintro _ ⟨p,⟨h,hy⟩,rfl⟩
      have hz : 0 ≤ p.2.2 := by
        rcases hy with he|he
        · simp [he]
        exact he.2.1
      exact ⟨h.1,h.2.1,h.2.2.1.trans (sub_le_self b hz),h.2.2.2⟩
    exact h ⟨x,hx,rfl⟩
  have hxy : ∀ p ∈ step a b c, p.2 = 0 ∨ p.2.1 = 1 := fun _ h => h.2.imp_right And.left
  have gen (z : ℝ) (hz : z ∈ Icc 0 c) : ((0 : Old n),1,z) ∈ step a b c :=
    ⟨zero_old a (sub_nonneg.mpr (hz.2.trans hcb)),Or.inr ⟨rfl,hz⟩⟩
  have he : ∀ x, H (x,0) = L x := by simp [H]
  rw [geometry hf hb hp hxy (gen 0 ⟨le_rfl,hc.le⟩) (gen c ⟨hc.le,le_rfl⟩) hc.ne he hv]
  have ht (z : ℝ) : one_step_lifting_tight_point c (residual a b L d) α β z ↔
      ∃ i, (i,1,z) ∈ slice (step a b c) H d := by
    constructor
    · rintro ⟨hz,heq⟩
      obtain ⟨x,hx,ht,_⟩ := optimum a b L d ha (hz.2.trans hcb)
      refine ⟨x,⟨hx,Or.inr ⟨rfl,hz⟩⟩,?_⟩
      simp only [H,lifted_apply,mul_one]
      linarith
    · rintro ⟨x,⟨hx,hz⟩,heq⟩
      have hz : z ∈ Icc 0 c := (hz.resolve_left (by simp)).2
      obtain ⟨q,_,hq,hm⟩ := optimum a b L d ha (hz.2.trans hcb)
      simp only [H,lifted_apply,mul_one] at heq
      exact ⟨hz,le_antisymm ((valid_iff a b c L d α β ha hcb h0).mp hv z hz)
        (by linarith [hm x hx])⟩
  constructor
  · rintro ⟨i,j,r,s,hi,hj,hne⟩
    exact ⟨r,s,hne,(ht r).mpr ⟨i,hi⟩,(ht s).mpr ⟨j,hj⟩⟩
  · rintro ⟨r,s,hne,hr,hs⟩
    obtain ⟨i,hi⟩ := (ht r).mp hr
    obtain ⟨j,hj⟩ := (ht s).mp hs
    exact ⟨i,j,r,s,hi,hj,hne⟩

end
end Lift712
