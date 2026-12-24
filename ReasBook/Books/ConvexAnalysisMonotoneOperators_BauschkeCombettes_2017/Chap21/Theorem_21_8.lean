/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Topology.Sion
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Lemma_2_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_37
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Definition_20_51
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap21.Theorem_21_1

open Set
open ERealFunction
open scoped InnerProductSpace Pointwise SetValuedOperator

universe u

namespace SetValuedOperator

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

attribute [-instance] Prod.toNorm Prod.seminormedAddCommGroup Prod.normedAddCommGroup
attribute [-instance] Prod.normedSpace Prod.pseudoMetricSpaceMax

-- This item works on `H × H` with the `ℓ²` product Hilbert structure used by the Chapter 15/20
-- `ERealFunction` API. Keep these instances local so the file can override the default max-product
-- `Prod` instances without changing inference elsewhere in the project.
attribute [local instance] ERealFunction.prod_pseudoMetricSpace_l2
attribute [local instance] ERealFunction.prod_normedAddCommGroup_l2
attribute [local instance] ERealFunction.prod_normedSpace_l2
attribute [local instance] ERealFunction.prod_innerProductSpace_l2
attribute [local instance] ERealFunction.prod_completeSpace_l2

/-- Debrunner--Flor helper: the constant output shift of `A` by `-w`. -/
private abbrev outputShift (A : SetValuedOperator H H) (w : H) : SetValuedOperator H H :=
  fun x ↦ (fun u : H ↦ -w + u) '' A x

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Debrunner--Flor helper: membership in the constant output shift of `A` by `-w` is exactly
membership in `A` after adding `w` back to the output. -/
private theorem mem_outputShift_iff
    (A : SetValuedOperator H H) (w x u : H) :
    u ∈ outputShift A w x ↔ u + w ∈ A x := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [neg_add_cancel_comm]
  · intro hu
    refine ⟨u + w, hu, ?_⟩
    change -w + (u + w) = u
    abel

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Debrunner--Flor helper: graph membership in the constant output shift of `A` by `-w`
matches graph membership in `A` after translating the output by `w`. -/
private theorem mem_graph_outputShift_iff
    (A : SetValuedOperator H H) (w x u : H) :
    (x, u) ∈ gra (outputShift A w) ↔
      (x, u + w) ∈ gra A :=
  mem_outputShift_iff A w x u

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Debrunner--Flor helper: the constant output shift by `-w` preserves the domain of `A`. -/
private theorem outputShift_dom_eq
    (A : SetValuedOperator H H) (w : H) :
    (outputShift A w).dom = A.dom :=
  Set.ext fun _ ↦ Set.image_nonempty

omit [CompleteSpace H] in
/-- Debrunner--Flor helper: the constant output shift of a monotone operator remains monotone. -/
private theorem outputShift_isMonotone
    (A : SetValuedOperator H H) (hA_mono : A.IsMonotone) (w : H) :
    (outputShift A w).IsMonotone := by
  intro x u y v hu hv
  have h := hA_mono ((mem_graph_outputShift_iff A w x u).1 hu)
    ((mem_graph_outputShift_iff A w y v).1 hv)
  rwa [add_sub_add_right_eq_sub] at h

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Debrunner--Flor helper: a nonempty graph stays nonempty under the constant output shift
by `-w`. -/
private theorem outputShift_graph_nonempty
    (A : SetValuedOperator H H) (hA_graph : (gra A).Nonempty) (w : H) :
    (gra (outputShift A w)).Nonempty := by
  obtain ⟨⟨x, u⟩, hu⟩ := hA_graph
  refine ⟨(x, u - w), (mem_graph_outputShift_iff A w x (u - w)).2 ?_⟩
  rwa [sub_add_cancel]

omit [CompleteSpace H] in
/-- Debrunner--Flor helper: monotonicity of the inserted graph for the output-shifted operator
at `(x, -x)` transfers to the inserted graph of `A` at `(x, w - x)`. -/
private theorem insert_graph_isMonotone_of_outputShift
    (A : SetValuedOperator H H) (w x : H)
    (hinsert :
      SetRel.IsMonotone
        (Set.insert (x, -x) (gra (outputShift A w)))) :
    SetRel.IsMonotone (Set.insert (x, w - x) (gra A)) := by
  -- Subtracting `w` from the outputs maps the second relation into the first one.
  have hshift : ∀ {a b : H}, (a, b) ∈ Set.insert (x, w - x) (gra A) →
      (a, b - w) ∈ Set.insert (x, -x) (gra (outputShift A w)) := by
    rintro a b (hab | hab)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      exact Or.inl (Prod.ext rfl (by simp))
    · refine Or.inr ((mem_graph_outputShift_iff A w a (b - w)).2 ?_)
      rwa [sub_add_cancel]
  intro a u b v hu hv
  have h := hinsert (hshift hu) (hshift hv)
  rwa [sub_sub_sub_cancel_right] at h

omit [CompleteSpace H] in
/-- Debrunner--Flor helper: the Fitzpatrick inequality at `(x, u)` says exactly that `(x, u)` is
monotonically related to the graph of `A`. -/
private theorem fitzpatrickFunction_le_pairing_iff (A : SetValuedOperator H H) (x u : H) :
    F[A] (x, u) ≤ pairing (x, u) ↔
      ∀ ⦃y v : H⦄, (y, v) ∈ gra A → 0 ≤ ⟪y - x, v - u⟫_ℝ := by
  constructor
  · intro h y v hyv
    have hle : ((⟪y, u⟫_ℝ + ⟪x, v⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal) ≤ ((⟪x, u⟫_ℝ : ℝ) : EReal) :=
      (le_iSup (fun p : gra A ↦
        ((⟪p.1.1, u⟫_ℝ + ⟪x, p.1.2⟫_ℝ - ⟪p.1.1, p.1.2⟫_ℝ : ℝ) : EReal)) ⟨(y, v), hyv⟩).trans h
    rw [EReal.coe_le_coe_iff] at hle
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith
  · intro h
    refine iSup_le fun p ↦ ?_
    have hp := h (y := p.1.1) (v := p.1.2) p.2
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hp
    rw [pairing_apply, EReal.coe_le_coe_iff]
    linarith

omit [CompleteSpace H] in
/-- Debrunner--Flor helper: any graph point of a monotone extension of `A` already yields the
Fitzpatrick inequality `F[A] (x, u) ≤ pairing (x, u)` for the original operator. -/
private theorem fitzpatrickFunction_le_inner_of_mem_graph_extension
    (A Atilde : SetValuedOperator H H) (hA_mono : A.IsMonotone)
    (hAtilde_mono : Atilde.IsMonotone) (hA_le : A ≤ Atilde) {x u : H}
    (hxu : (x, u) ∈ gra Atilde) :
    F[A] (x, u) ≤ pairing (x, u) := by
  have _ := hA_mono
  exact (fitzpatrickFunction_le_pairing_iff A x u).2 fun y v hyv ↦ hAtilde_mono (hA_le y hyv) hxu

omit [CompleteSpace H] in
/-- Debrunner--Flor helper: along a convex combination, `x ↦ ⟪y - x, v + x⟫` exceeds the
interpolated value by a multiple of the squared distance; in particular it is concave. -/
private theorem inner_sub_add_combo (y v x z : H) {a b : ℝ} (hab : a + b = 1) :
    ⟪y - (a • x + b • z), v + (a • x + b • z)⟫_ℝ =
      a * ⟪y - x, v + x⟫_ℝ + b * ⟪y - z, v + z⟫_ℝ + a * b * ‖x - z‖ ^ 2 := by
  obtain rfl : b = 1 - a := by linarith
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x z]
  ring

omit [CompleteSpace H] in
/-- Debrunner--Flor helper: the points `x` with `0 ≤ ⟪y - x, v + x⟫` form a closed ball. -/
private theorem mem_closedBall_iff_inner_nonneg (y v x : H) :
    x ∈ Metric.closedBall ((1 / 2 : ℝ) • (y - v)) ‖(1 / 2 : ℝ) • (y + v)‖ ↔
      0 ≤ ⟪y - x, v + x⟫_ℝ := by
  have hid : ⟪y - x, v + x⟫_ℝ =
      ‖(1 / 2 : ℝ) • (y + v)‖ ^ 2 - ‖x - (1 / 2 : ℝ) • (y - v)‖ ^ 2 := by
    have hy : y - x = (1 / 2 : ℝ) • (y + v) - (x - (1 / 2 : ℝ) • (y - v)) := by module
    have hv : v + x = (1 / 2 : ℝ) • (y + v) + (x - (1 / 2 : ℝ) • (y - v)) := by module
    rw [hy, hv, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (x - (1 / 2 : ℝ) • (y - v))]
    ring
  rw [hid, sub_nonneg, mem_closedBall_iff_norm, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

omit [CompleteSpace H] in
/-- Debrunner--Flor helper: for finitely many pairwise monotonically related points `(y i, v i)`,
some point `x` in the convex hull of the `y i` satisfies `0 ≤ ⟪y i - x, v i + x⟫` for all `i`. If
not, Sion's minimax theorem gives weights `μ` for which the weighted sum of these numbers is
negative on the whole convex hull; at the barycenter of the `y i` this contradicts monotonicity. -/
private theorem exists_mem_convexHull_forall_inner_nonneg {ι : Type*} [Finite ι] [Nonempty ι]
    (y v : ι → H) (hmono : ∀ i j, 0 ≤ ⟪y i - y j, v i - v j⟫_ℝ) :
    ∃ x ∈ convexHull ℝ (Set.range y), ∀ i, 0 ≤ ⟪y i - x, v i + x⟫_ℝ := by
  classical
  cases nonempty_fintype ι
  by_contra hcon
  push Not at hcon
  let g : H → (ι → ℝ) → ℝ := fun x μ ↦ ∑ i, μ i * -⟪y i - x, v i + x⟫_ℝ
  have hg_left : ∀ μ, Continuous fun x ↦ g x μ := fun μ ↦ by fun_prop
  have hg_right : ∀ x, Continuous fun μ ↦ g x μ := fun x ↦ by fun_prop
  have hg_convex : ∀ μ ∈ stdSimplex ℝ ι,
      _root_.ConvexOn ℝ (convexHull ℝ (Set.range y)) fun x ↦ g x μ := by
    intro μ hμ
    refine ⟨convex_convexHull ℝ _, fun x _ z _ a b ha hb hab ↦ ?_⟩
    change g (a • x + b • z) μ ≤ a * g x μ + b * g z μ
    simp only [g, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [inner_sub_add_combo (y i) (v i) x z hab]
    have hnonneg : 0 ≤ μ i * (a * b * ‖x - z‖ ^ 2) :=
      mul_nonneg (hμ.1 i) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    linarith
  have hg_concave : ∀ x, _root_.ConcaveOn ℝ (stdSimplex ℝ ι) fun μ ↦ g x μ := by
    intro x
    refine ⟨convex_stdSimplex ℝ ι, fun μ _ ν _ a b _ _ _ ↦ le_of_eq ?_⟩
    change a * g x μ + b * g x ν = g x (a • μ + b • ν)
    simp only [g, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨μ, hμ, hpos⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (f := g)
    (Set.range_nonempty y).convexHull ((Set.finite_range y).isCompact_convexHull (𝕜 := ℝ))
    (fun μ _ ↦ (hg_left μ).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun μ hμ ↦ (hg_convex μ hμ).quasiconvexOn) (convex_stdSimplex ℝ ι)
    (fun x _ ↦ (hg_right x).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ ↦ (hg_concave x).quasiconcaveOn) (convex_convexHull ℝ _)
    (s := Set.range fun i : ι ↦ Pi.single i (1 : ℝ)) (Set.finite_range _)
    (by rintro _ ⟨i, rfl⟩; exact single_mem_stdSimplex ℝ i) (t := 0) fun x hx ↦ by
      obtain ⟨i, hi⟩ := hcon x hx
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      have hvalue : g x (Pi.single i 1) = -⟪y i - x, v i + x⟫_ℝ := by
        change ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j * -⟪y j - x, v j + x⟫_ℝ = _
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]
      rw [hvalue]
      linarith
  -- Evaluate at the barycenter `x` with the weights `μ`.
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ i, μ i • y i := ⟨_, rfl⟩
  have hxmem : x ∈ convexHull ℝ (Set.range y) := by
    rw [hx]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hμ.1 i) hμ.2
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  have hbary : ∀ i, y i - x = ∑ j, μ j • (y i - y j) := fun i ↦ by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hμ.2, one_smul, hx]
  have hzero : ∑ i, μ i * ⟪y i - x, x⟫_ℝ = 0 := by
    have h : ∑ i, μ i • (y i - x) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, hμ.2, one_smul, ← hx, sub_self]
    simp only [← real_inner_smul_left]
    rw [← sum_inner, h, inner_zero_left]
  have hdouble : ∑ i, μ i * ⟪y i - x, v i⟫_ℝ = ∑ i, ∑ j, μ i * μ j * ⟪y i - y j, v i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbary i, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, mul_assoc]
  have hswap : ∑ i, ∑ j, μ i * μ j * ⟪y i - y j, v i⟫_ℝ =
      ∑ i, ∑ j, μ i * μ j * -⟪y i - y j, v j⟫_ℝ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_neg_left, neg_sub, mul_comm (μ j)]
  have hsum : 0 ≤ (∑ i, ∑ j, μ i * μ j * ⟪y i - y j, v i⟫_ℝ) +
      ∑ i, ∑ j, μ i * μ j * -⟪y i - y j, v j⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [← mul_add, ← sub_eq_add_neg, ← inner_sub_right]
    exact mul_nonneg (mul_nonneg (hμ.1 i) (hμ.1 j)) (hmono i j)
  have hvalue : g x μ = -(∑ i, μ i * ⟪y i - x, v i⟫_ℝ + ∑ i, μ i * ⟪y i - x, x⟫_ℝ) := by
    simp only [g, inner_add_right]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlt := hpos x hxmem
  rw [hvalue, hzero, hdouble] at hlt
  linarith

/-- Debrunner--Flor helper: some `x` in the closed convex hull of the domain satisfies
`F[A] (x, -x) ≤ pairing (x, -x)`. The admissible sets of single graph points are intersections of
the hull with closed balls, hence weakly compact, and finitely many of them always meet. -/
private theorem exists_mem_closureConvexHullDom_fitzpatrick_le_pairing_at_zero
    (A : SetValuedOperator H H) (hA_mono : A.IsMonotone) (hA_graph : (gra A).Nonempty) :
    ∃ x ∈ closure (convexHull ℝ A.dom), F[A] (x, -x) ≤ pairing (x, -x) := by
  classical
  let K : gra A → Set H := fun p ↦ closure (convexHull ℝ A.dom) ∩
    Metric.closedBall ((1 / 2 : ℝ) • (p.1.1 - p.1.2)) ‖(1 / 2 : ℝ) • (p.1.1 + p.1.2)‖
  have hcompact : ∀ p, IsCompact (toWeakSpace ℝ H '' K p) := fun p ↦
    weaklyCompact_of_bounded_closed_convex (Metric.isBounded_closedBall.subset inter_subset_right)
      (isClosed_closure.inter Metric.isClosed_closedBall)
      ((convex_convexHull ℝ _).closure.inter (convex_closedBall _ _))
  have : T2Space (WeakSpace ℝ H) := innerProductSpace_weakSpace_t2Space
  obtain ⟨p₀, hp₀⟩ := hA_graph
  have hinter : (toWeakSpace ℝ H '' K ⟨p₀, hp₀⟩ ∩ ⋂ p, toWeakSpace ℝ H '' K p).Nonempty := by
    refine (hcompact _).inter_iInter_nonempty _ (fun p ↦ (hcompact p).isClosed) fun s ↦ ?_
    have : Nonempty {p // p ∈ insert (⟨p₀, hp₀⟩ : gra A) s} := ⟨⟨_, Finset.mem_insert_self _ _⟩⟩
    obtain ⟨x, hx, hxs⟩ := exists_mem_convexHull_forall_inner_nonneg
      (fun p : {p // p ∈ insert (⟨p₀, hp₀⟩ : gra A) s} ↦ p.1.1.1) (fun p ↦ p.1.1.2)
      fun p q ↦ hA_mono p.1.2 q.1.2
    have hxC : x ∈ closure (convexHull ℝ A.dom) := subset_closure
      (convexHull_mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, p.1.2⟩) hx)
    have hxK : ∀ p ∈ insert (⟨p₀, hp₀⟩ : gra A) s, x ∈ K p := fun p hp ↦
      ⟨hxC, (mem_closedBall_iff_inner_nonneg _ _ x).2 (hxs ⟨p, hp⟩)⟩
    exact ⟨toWeakSpace ℝ H x, ⟨x, hxK _ (Finset.mem_insert_self _ _), rfl⟩,
      Set.mem_iInter₂.2 fun p hp ↦ ⟨x, hxK p (Finset.mem_insert_of_mem hp), rfl⟩⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxall⟩ := hinter
  refine ⟨x, hx.1, (fitzpatrickFunction_le_pairing_iff A x (-x)).2 fun y v hyv ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := Set.mem_iInter.1 hxall ⟨(y, v), hyv⟩
  rw [(toWeakSpace ℝ H).injective hxx'] at hx'
  rw [sub_neg_eq_add]
  exact (mem_closedBall_iff_inner_nonneg y v x).1 hx'.2

/-- Debrunner--Flor helper: for every `w`, some
`x ∈ closure (convexHull ℝ A.dom)` satisfies `F[A] (x, w - x) ≤ pairing (x, w - x)`. -/
theorem exists_mem_closure_convexHull_dom_fitzpatrick_le_pairing
    (A : SetValuedOperator H H) (hA_mono : A.IsMonotone) (hA_graph : (gra A).Nonempty) (w : H) :
    ∃ x ∈ closure (convexHull ℝ A.dom), F[A] (x, w - x) ≤ pairing (x, w - x) := by
  -- Apply the case `w = 0` to the shifted operator `A - w`.
  obtain ⟨x, hx, hle⟩ := exists_mem_closureConvexHullDom_fitzpatrick_le_pairing_at_zero
    (outputShift A w) (outputShift_isMonotone A hA_mono w) (outputShift_graph_nonempty A hA_graph w)
  rw [outputShift_dom_eq] at hx
  rw [fitzpatrickFunction_le_pairing_iff] at hle
  refine ⟨x, hx, (fitzpatrickFunction_le_pairing_iff A x (w - x)).2 fun y v hyv ↦ ?_⟩
  have h := hle ((mem_graph_outputShift_iff A w y (v - w)).2 (by rwa [sub_add_cancel]))
  rwa [show v - w - -x = v - (w - x) by abel] at h

/-- Auxiliary closure-level witness behind Theorem 21.8: if `A : H → 2^H` is monotone with
`gra A ≠ ∅`, then for every `w ∈ H` there exists
`x ∈ closure (convexHull ℝ A.dom)` such that
`0 ≤ inf_{(y,v) ∈ gra A} ⟪y - x, v - (w - x)⟫`. -/
theorem exists_mem_closureConvexHullDom_fitzpatrick_le_pairing_zero
    (A : SetValuedOperator H H) (hA_mono : A.IsMonotone) (hA_graph : (gra A).Nonempty) (w : H) :
    ∃ x ∈ closure (convexHull ℝ A.dom),
      (0 : EReal) ≤
        ⨅ p : gra A, ((⟪p.1.1 - x, p.1.2 - (w - x)⟫_ℝ : ℝ) : EReal) := by
  obtain ⟨x, hx, hle⟩ :=
    exists_mem_closure_convexHull_dom_fitzpatrick_le_pairing A hA_mono hA_graph w
  exact ⟨x, hx, le_iInf fun p ↦
    EReal.coe_nonneg.2 ((fitzpatrickFunction_le_pairing_iff A x (w - x)).1 hle p.2)⟩

/-- Theorem 21.8. (Debrunner--Flor) If `A : H → 2^H` is monotone with `gra A ≠ ∅` and
`convexHull ℝ A.dom` is closed, then for every `w ∈ H` there exists
`x ∈ convexHull ℝ A.dom` such that
`0 ≤ inf_{(y,v) ∈ gra A} ⟪y - x, v - (w - x)⟫`.

The auxiliary closure-level witness theorem and the real-line counterexample to the stronger
unqualified convex-hull claim are recorded nearby. -/
theorem exists_mem_convexHull_dom_nonneg_inf
    (A : SetValuedOperator H H) (hA_mono : A.IsMonotone) (hA_graph : (gra A).Nonempty)
    (hA_closed : IsClosed (convexHull ℝ A.dom))
    (w : H) :
    ∃ x ∈ convexHull ℝ A.dom,
      (0 : EReal) ≤
        ⨅ p : gra A, ((⟪p.1.1 - x, p.1.2 - (w - x)⟫_ℝ : ℝ) : EReal) := by
  have h := exists_mem_closureConvexHullDom_fitzpatrick_le_pairing_zero A hA_mono hA_graph w
  rwa [hA_closed.closure_eq] at h

/-!
The auxiliary results below keep track of the closure-level witness theorem together with
diagnostic counterexample material for the stronger literal source display (21.24).
-/

/-- Auxiliary real-line counterexample to the source display (21.24): the open-interval zero
operator on `ℝ` is monotone with nonempty graph, but for `w = 0` there is no
`x ∈ convexHull ℝ A.dom` satisfying the displayed infimum inequality. -/
private theorem openIntervalZeroOperator_noConvexHullWitness :
    let A : SetValuedOperator ℝ ℝ :=
      fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then ({(0 : ℝ)} : Set ℝ) else ∅
    A.IsMonotone ∧
      (gra A).Nonempty ∧
      ¬ (∃ x ∈ convexHull ℝ A.dom,
          (0 : EReal) ≤
            ⨅ p : gra A, ((⟪p.1.1 - x, p.1.2 - ((0 : ℝ) - x)⟫_ℝ : ℝ) : EReal)) := by
  intro A
  have hvalue : ∀ {x u : ℝ}, u ∈ A x ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ u = 0 := by
    intro x u
    change u ∈ (if x ∈ Set.Ioo (0 : ℝ) 1 then ({(0 : ℝ)} : Set ℝ) else ∅) ↔ _
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [if_pos hx, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨hx, h⟩, And.right⟩
    · rw [if_neg hx]
      exact ⟨False.elim, fun h ↦ hx h.1⟩
  have hdom : A.dom = Set.Ioo (0 : ℝ) 1 := Set.ext fun x ↦
    ⟨fun ⟨u, hu⟩ ↦ (hvalue.1 hu).1, fun hx ↦ ⟨0, hvalue.2 ⟨hx, rfl⟩⟩⟩
  refine ⟨?_, ⟨(1 / 2, 0), hvalue.2 ⟨by norm_num, rfl⟩⟩, ?_⟩
  · intro x u y v hu hv
    have hu0 : u = 0 := (hvalue.1 hu).2
    have hv0 : v = 0 := (hvalue.1 hv).2
    rw [hu0, hv0, sub_self, inner_zero_right]
  · rintro ⟨x, hx, hle⟩
    rw [hdom, (convex_Ioo (0 : ℝ) 1).convexHull_eq] at hx
    -- The graph point `(x / 2, 0)` violates the inequality.
    have hhalf : (0 : ℝ) ∈ A (x / 2) :=
      hvalue.2 ⟨⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩, rfl⟩
    have h : (0 : EReal) ≤ ((⟪x / 2 - x, (0 : ℝ) - (0 - x)⟫_ℝ : ℝ) : EReal) :=
      hle.trans (iInf_le (fun p : gra A ↦
        ((⟪p.1.1 - x, p.1.2 - ((0 : ℝ) - x)⟫_ℝ : ℝ) : EReal)) ⟨(x / 2, 0), hhalf⟩)
    rw [EReal.coe_nonneg] at h
    have h' : 0 ≤ ((0 : ℝ) - (0 - x)) * (x / 2 - x) := h
    nlinarith [hx.1]

end SetValuedOperator
