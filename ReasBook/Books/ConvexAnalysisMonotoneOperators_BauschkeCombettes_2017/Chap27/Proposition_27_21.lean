/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Lemma_1_24
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Proposition_6_45
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Proposition_9_30
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Corollary_16_48
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Example_16_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_17
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_27
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap27.Lemma_27_20
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap27.Proposition_27_14

open scoped BigOperators InnerProductSpace Set SetValuedOperator

noncomputable section

universe u

namespace ERealFunction

section ConvexInequalityConstraints

variable {H : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {m : ℕ}

local notation "MultiplierSpace" => EuclideanSpace ℝ (Fin m)

/-- The feasible set cut out by the finite family of convex inequalities `g_i(x) ≤ 0`. -/
def convexInequalityFeasibleSet
    (g : Fin m → H → Set.Ioi (⊥ : EReal)) : Set H :=
  {x : H | ∀ i : Fin m, (g i x : EReal) ≤ 0}

/-
The finite inequality feasible set is the intersection of the nonpositive sublevel sets
`lowerLevelSet (g i) 0`.
-/
omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem convexInequalityFeasibleSet_eq_iInter_lowerLevelSet
    (g : Fin m → H → Set.Ioi (⊥ : EReal)) :
    convexInequalityFeasibleSet g =
      ⋂ i : Fin m, lowerLevelSet (fun x : H ↦ (g i x : EReal)) 0 := by
  ext x
  simp [convexInequalityFeasibleSet, lowerLevelSet]

/-- The Slater condition from Proposition 27.21. -/
def ConvexInequalitySlaterCondition
    (f : H → Set.Ioi (⊥ : EReal))
    (g : Fin m → H → Set.Ioi (⊥ : EReal)) : Prop :=
  (∀ i : Fin m, {x : H | (g i x : EReal) ≤ 0} ⊆ interior (effectiveDomain (g i))) ∧
    (effectiveDomain f ∩ ⋂ i : Fin m, {x : H | (g i x : EReal) < 0}).Nonempty

/-- The weighted objective `x ↦ f(x) + ∑ i ν_i g_i(x)` attached to a multiplier vector `νbar`.
-/
def convexInequalityLagrangianObjective
    (f : H → Set.Ioi (⊥ : EReal))
    (g : Fin m → H → Set.Ioi (⊥ : EReal))
    (νbar : MultiplierSpace) : H → EReal :=
  fun x : H ↦ (f x : EReal) + ∑ i : Fin m, (νbar i : EReal) * (g i x : EReal)

/-- A subgradient KKT system for the finite convex inequality constraints at `xbar`. -/
class ConvexInequalitySubgradientKKTSystem
    (f : H → Set.Ioi (⊥ : EReal))
    (g : Fin m → H → Set.Ioi (⊥ : EReal))
    (xbar : H) (νbar : MultiplierSpace) (u : Fin m → H) : Prop where
  nonneg : ∀ i : Fin m, 0 ≤ νbar i
  subgradient : ∀ i : Fin m, u i ∈ (∂ (g i)) xbar
  stationarity : -∑ i : Fin m, νbar i • u i ∈ (∂ f) xbar
  feasible : ∀ i : Fin m, (g i xbar : EReal) ≤ 0
  complementary_slackness :
    ∀ i : Fin m, (νbar i : EReal) * (g i xbar : EReal) = 0

omit [CompleteSpace H] in
/-- A subgradient KKT witness is feasible for the finite inequality constraint set. -/
theorem ConvexInequalitySubgradientKKTSystem.mem_convexInequalityFeasibleSet
    {f : H → Set.Ioi (⊥ : EReal)} {g : Fin m → H → Set.Ioi (⊥ : EReal)}
    {xbar : H} {νbar : MultiplierSpace} {u : Fin m → H}
    (hKKT : ConvexInequalitySubgradientKKTSystem f g xbar νbar u) :
    xbar ∈ convexInequalityFeasibleSet g :=
  hKKT.feasible

/-- A gradient KKT system for the finite convex inequality constraints at `xbar`. -/
class ConvexInequalityGradientKKTSystem
    (g : Fin m → H → Set.Ioi (⊥ : EReal))
    (xbar gradf : H) (gradg : Fin m → H) (νbar : MultiplierSpace) : Prop where
  stationarity : gradf = -∑ i : Fin m, νbar i • gradg i
  nonneg : ∀ i : Fin m, 0 ≤ νbar i
  feasible : ∀ i : Fin m, (g i xbar : EReal) ≤ 0
  complementary_slackness :
    ∀ i : Fin m, (νbar i : EReal) * (g i xbar : EReal) = 0

omit [CompleteSpace H] in
/-- A gradient KKT witness is feasible for the finite inequality constraint set. -/
theorem ConvexInequalityGradientKKTSystem.mem_convexInequalityFeasibleSet
    {g : Fin m → H → Set.Ioi (⊥ : EReal)} {xbar gradf : H}
    {gradg : Fin m → H} {νbar : MultiplierSpace}
    (hKKT : ConvexInequalityGradientKKTSystem g xbar gradf gradg νbar) :
    xbar ∈ convexInequalityFeasibleSet g :=
  hKKT.feasible

/-- Helper for Proposition 27.21: a point where one constraint is strict lies in the interior of the
set cut out by that constraint. -/
private lemma mem_interior_lowerLevelSet_of_lt {g : H → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(H))
    {x₀ : H} (hx₀int : x₀ ∈ interior (effectiveDomain g)) (hx₀ : (g x₀ : EReal) < 0) :
    x₀ ∈ interior (lowerLevelSet g 0) := by
  rw [interior_effectiveDomain_eq_setOf_continuousAtOnEffectiveDomain_of_mem_gammaZero hg]
    at hx₀int
  obtain ⟨ρ, hρ, hball, hcont⟩ := hx₀int
  have hcoe : ∀ y ∈ Metric.ball x₀ ρ, (((g y : EReal).toReal : ℝ) : EReal) = g y := fun y hy ↦
    EReal.coe_toReal (ne_of_lt (hball hy)) (ne_of_gt (g y).2)
  have hneg : (g x₀ : EReal).toReal < 0 := by
    rw [← hcoe x₀ (Metric.mem_ball_self hρ)] at hx₀
    exact_mod_cast hx₀
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hρ, hcont.eventually_lt_const hneg] with y hy hylt
  change (g y : EReal) ≤ ((0 : ℝ) : EReal)
  rw [← hcoe y hy]
  exact EReal.coe_le_coe_iff.2 hylt.le

/-- Helper for Proposition 27.21: a normal vector to the set cut out by one constraint is a
nonnegative multiple of a subgradient of the constraint, with complementary slackness. -/
private lemma exists_multiplier_of_mem_normalCone {g : H → Set.Ioi (⊥ : EReal)} (hg : g ∈ Γ₀(H))
    (hdom : {y : H | (g y : EReal) ≤ 0} ⊆ interior (effectiveDomain g)) {x₀ x b : H}
    (hx₀ : (g x₀ : EReal) < 0) (hx : (g x : EReal) ≤ 0) (hb : b ∈ N[lowerLevelSet g 0] x) :
    ∃ ν : ℝ, 0 ≤ ν ∧ ∃ u ∈ (∂ g) x, b = ν • u ∧ (ν : EReal) * (g x : EReal) = 0 := by
  have hxint : x ∈ interior (effectiveDomain g) := hdom hx
  -- The domain contributes no normal directions, and `∂ g` is nonempty at `x`.
  have hnormal : N[effectiveDomain g] x = ({0} : Set H) :=
    (Set.mem_interior_iff_normalCone_eq_singleton_zero_of_convex hg.2.convex_effectiveDomain
      ⟨x, hxint⟩ (interior_subset hxint)).1 hxint
  obtain ⟨u₀, hu₀⟩ : ((∂ g) x).Nonempty := by
    rw [interior_effectiveDomain_eq_setOf_continuousAtOnEffectiveDomain_of_mem_gammaZero hg]
      at hxint
    exact (subdifferential_nonempty_and_weaklyCompact_of_continuousAtOnEffectiveDomain g hg.2
      hxint).1
  have hcone := normalCone_nonpositiveSublevel (g := g) (x := x) hg.2
    ⟨x₀, by simpa [strictLowerLevelSet] using hx₀⟩ (by simpa using hx)
  rw [hcone, hnormal] at hb
  have hzero : b = 0 → ∃ ν : ℝ, 0 ≤ ν ∧ ∃ u ∈ (∂ g) x, b = ν • u ∧
      (ν : EReal) * (g x : EReal) = 0 := fun h0 ↦
    ⟨0, le_rfl, u₀, hu₀, by rw [h0, zero_smul], by rw [EReal.coe_zero, zero_mul]⟩
  by_cases h0 : (g x : EReal) = 0
  · rw [if_pos h0] at hb
    rcases hb with hb | hb
    · exact hzero hb
    · obtain ⟨a, ha, u, hu, hau⟩ :=
        (mem_cone_iff_exists_pos_smul_mem (convex_subdifferential g x)).1 hb
      exact ⟨a, ha.le, u, hu, hau.symm, by rw [h0, mul_zero]⟩
  · rw [if_neg h0] at hb
    exact hzero hb

/-- Helper for Proposition 27.21: existence of multipliers, by induction on the number of
constraints. The last constraint is absorbed into the objective as an indicator function. -/
private lemma exists_multipliers_of_forall_le : ∀ {m : ℕ} {F : H → Set.Ioi (⊥ : EReal)},
    F ∈ Γ₀(H) → ∀ {g : Fin m → H → Set.Ioi (⊥ : EReal)}, (∀ i, g i ∈ Γ₀(H)) →
      (∀ i, {y : H | (g i y : EReal) ≤ 0} ⊆ interior (effectiveDomain (g i))) →
        ∀ {x₀ : H}, x₀ ∈ effectiveDomain F → (∀ i, (g i x₀ : EReal) < 0) →
          ∀ {x : H}, (∀ i, (g i x : EReal) ≤ 0) →
            (∀ y, (∀ i, (g i y : EReal) ≤ 0) → (F x : EReal) ≤ (F y : EReal)) →
              ∃ (ν : Fin m → ℝ) (u : Fin m → H), (∀ i, 0 ≤ ν i) ∧ (∀ i, u i ∈ (∂ (g i)) x) ∧
                -∑ i, ν i • u i ∈ (∂ F) x ∧ ∀ i, (ν i : EReal) * (g i x : EReal) = 0 := by
  intro m
  induction m with
  | zero =>
    intro F _ g _ _ x₀ _ _ x _ hmin
    refine ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_,
      fun i ↦ i.elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
    refine (mem_subdifferential_iff _ _ _).2 fun y ↦ ?_
    change ((⟪y - x, 0⟫_ℝ : ℝ) : EReal) + (F x : EReal) ≤ (F y : EReal)
    rw [inner_zero_right, EReal.coe_zero, zero_add]
    exact hmin y fun i ↦ i.elim0
  | succ m ih =>
    intro F hF g hg hdom x₀ hx₀F hx₀ x hx hmin
    obtain ⟨C, hC⟩ : ∃ C : Set H, C = lowerLevelSet (g (Fin.last m)) 0 := ⟨_, rfl⟩
    have hmemC : ∀ y, y ∈ C ↔ (g (Fin.last m) y : EReal) ≤ 0 := fun y ↦ by
      rw [hC]
      simp
    have hx₀C : x₀ ∈ interior C := by
      rw [hC]
      exact mem_interior_lowerLevelSet_of_lt (hg _) (hdom _ (hx₀ _).le) (hx₀ _)
    have hC_nonempty : C.Nonempty := ⟨x₀, interior_subset hx₀C⟩
    have hι : ι[C] ∈ Γ₀(H) := by
      refine indicator_mem_gammaZero_of_nonempty_isClosed_convex hC_nonempty ?_ ?_
      · rw [hC]
        exact (lowerSemicontinuous_iff_isClosed_lowerLevelSet _).1 (hg _).1 0
      · rw [hC]
        exact convex_lowerLevelSet_asEReal_of_mem_gammaZero (hg _) 0
    have hregular : (effectiveDomain F ∩ interior (effectiveDomain ι[C])).Nonempty :=
      ⟨x₀, hx₀F, by rwa [effectiveDomain_indicator]⟩
    have hF' : F + ι[C] ∈ Γ₀(H) := pointwiseAdd_mem_gammaZero F ι[C] hF hι
      (hregular.mono (Set.inter_subset_inter_right _ interior_subset))
    have hin : ∀ y ∈ C, ((F + ι[C]) y : EReal) = (F y : EReal) := fun y hy ↦ by
      rw [add_apply, indicator_apply, Set.indicator_of_notMem (by simpa using hy), add_zero]
    have hout : ∀ y ∉ C, ((F + ι[C]) y : EReal) = ⊤ := fun y hy ↦ by
      rw [add_apply, indicator_apply, Set.indicator_of_mem (by simpa using hy),
        EReal.add_top_of_ne_bot (ne_of_gt (F y).2)]
    have hxC : x ∈ C := (hmemC x).2 (hx _)
    obtain ⟨ν, u, hν, hu, hstat, hslack⟩ := ih hF' (fun i ↦ hg i.castSucc)
      (fun i ↦ hdom i.castSucc) (x₀ := x₀)
      (by
        change ((F + ι[C]) x₀ : EReal) < ⊤
        rw [hin x₀ (interior_subset hx₀C)]
        exact hx₀F)
      (fun i ↦ hx₀ i.castSucc) (x := x) (fun i ↦ hx i.castSucc) (by
        intro y hy
        rw [hin x hxC]
        by_cases hyC : y ∈ C
        · rw [hin y hyC]
          exact hmin y (Fin.lastCases ((hmemC y).1 hyC) hy)
        · rw [hout y hyC]
          exact le_top)
    -- Split the subgradient of `F + ι_C` and read off the last multiplier from the normal cone.
    rw [subdifferential_add_eq_add_of_inter_dom_or_dom_univ_or_ri hF hι (Or.inl hregular),
      subdifferential_setIndicator_eq_normalCone C hC_nonempty] at hstat
    obtain ⟨a, ha, b, hb, hab⟩ := hstat
    rw [hC] at hb
    obtain ⟨νl, hνl, ul, hul, hbl, hslackl⟩ :=
      exists_multiplier_of_mem_normalCone (hg _) (hdom _) (hx₀ _) (hx _) hb
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) ν νl, Fin.snoc (α := fun _ ↦ H) u ul, ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact hν i
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact hu i
    · have hsum :
          -∑ i, Fin.snoc (α := fun _ ↦ ℝ) ν νl i • Fin.snoc (α := fun _ ↦ H) u ul i = a := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hab' : a + b = -∑ i, ν i • u i := hab
        rw [neg_add, ← hab', ← hbl]
        abel
      rw [hsum]
      exact ha
    · refine Fin.lastCases ?_ fun i ↦ ?_
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact hslack i

/-- Helper for Proposition 27.21: the coercion to `EReal` commutes with finite sums. -/
private lemma coe_sum_eq {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

omit [CompleteSpace H] in
/-- Helper for Proposition 27.21: at a KKT point, each multiplier times the inner product with its
subgradient is below the weighted constraint value. -/
private lemma coe_mul_inner_le_mul {g : H → Set.Ioi (⊥ : EReal)} {x u : H} {ν : ℝ} (hν : 0 ≤ ν)
    (hu : u ∈ (∂ g) x) (hslack : (ν : EReal) * (g x : EReal) = 0) (y : H) :
    ((ν * ⟪y - x, u⟫_ℝ : ℝ) : EReal) ≤ (ν : EReal) * (g y : EReal) := by
  rcases hν.eq_or_lt with rfl | hpos
  · rw [zero_mul, EReal.coe_zero, zero_mul]
  have hgx : (g x : EReal) = 0 :=
    (mul_eq_zero.1 hslack).resolve_left (by exact_mod_cast hpos.ne')
  have h : ((⟪y - x, u⟫_ℝ : ℝ) : EReal) + (g x : EReal) ≤ (g y : EReal) :=
    (mem_subdifferential_iff _ _ _).1 hu y
  rw [hgx, add_zero] at h
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hν)

omit [CompleteSpace H] in
/-- Helper for Proposition 27.21: at a KKT point, `f xbar` is at most the value of the Lagrangian
objective at every point. -/
private lemma le_add_sum_of_kkt {f : H → Set.Ioi (⊥ : EReal)}
    {g : Fin m → H → Set.Ioi (⊥ : EReal)} {xbar : H} {νbar : MultiplierSpace} {u : Fin m → H}
    (hKKT : ConvexInequalitySubgradientKKTSystem f g xbar νbar u) (y : H) :
    (f xbar : EReal) ≤ (f y : EReal) + ∑ i, (νbar i : EReal) * (g i y : EReal) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ i, νbar i * ⟪y - xbar, u i⟫_ℝ := ⟨_, rfl⟩
  have hstat : ((-s : ℝ) : EReal) + (f xbar : EReal) ≤ (f y : EReal) := by
    have h : ((⟪y - xbar, -∑ i, νbar i • u i⟫_ℝ : ℝ) : EReal) + (f xbar : EReal) ≤ (f y : EReal) :=
      (mem_subdifferential_iff _ _ _).1 hKKT.stationarity y
    have hinner : ⟪y - xbar, -∑ i, νbar i • u i⟫_ℝ = -s := by
      rw [inner_neg_right, inner_sum, hs]
      simp only [real_inner_smul_right]
    rwa [hinner] at h
  have hsum : ((s : ℝ) : EReal) ≤ ∑ i, (νbar i : EReal) * (g i y : EReal) := by
    rw [hs, coe_sum_eq]
    exact Finset.sum_le_sum fun i _ ↦ coe_mul_inner_le_mul (hKKT.nonneg i) (hKKT.subgradient i)
      (hKKT.complementary_slackness i) y
  calc (f xbar : EReal) = (((-s : ℝ) : EReal) + (f xbar : EReal)) + ((s : ℝ) : EReal) := by
        rw [add_right_comm, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
    _ ≤ (f y : EReal) + ∑ i, (νbar i : EReal) * (g i y : EReal) := add_le_add hstat hsum

/-- Proposition 27.21 (1): let `f ∈ Γ₀(H)` and let `(g_i)_{i ∈ Fin m}` be a finite family in
`Γ₀(H)` satisfying the Slater condition. Then
`xbar` solves `minimize f(x)` subject to `g_i(x) ≤ 0` for every `i` if and only if there exist
nonnegative multipliers `νbar` and subgradients `u i ∈ ∂ g_i(xbar)` such that
`-∑ i, νbar_i • u_i ∈ ∂ f(xbar)` and every constraint satisfies feasibility together with
complementary slackness. The source assumes a positive number of constraints, but that positivity
hypothesis is redundant for the finite-family KKT statement, so it is omitted. -/
theorem mem_argmin_convexInequalityFeasibleSet_iff_exists_nonneg_multipliers_subgradient_of_slater
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : Fin m → H → Set.Ioi (⊥ : EReal)} (hg : ∀ i : Fin m, g i ∈ Γ₀(H))
    (hslater : ConvexInequalitySlaterCondition f g)
    {xbar : H} :
    xbar ∈ Argmin[convexInequalityFeasibleSet g] f.asEReal ↔
      ∃ νbar : MultiplierSpace,
        ∃ u : Fin m → H,
          ConvexInequalitySubgradientKKTSystem f g xbar νbar u := by
  rw [mem_argminOn_iff]
  constructor
  · rintro ⟨hxbar, hmin⟩
    obtain ⟨hdom, x₀, hx₀f, hx₀⟩ := hslater
    rw [Set.mem_iInter] at hx₀
    obtain ⟨ν, u, hν, hu, hstat, hslack⟩ :=
      exists_multipliers_of_forall_le hf hg hdom hx₀f hx₀ hxbar fun y hy ↦ hmin hy
    exact ⟨WithLp.toLp 2 ν, u, ⟨hν, hu, hstat, hxbar, hslack⟩⟩
  · rintro ⟨νbar, u, hKKT⟩
    refine ⟨hKKT.feasible, fun y hy ↦ ?_⟩
    -- On the feasible set the weighted constraints are nonpositive.
    have hle := le_add_sum_of_kkt hKKT y
    have hsum : ∑ i, (νbar i : EReal) * (g i y : EReal) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦
        mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (hKKT.nonneg i)) (hy i)
    exact hle.trans ((add_le_add le_rfl hsum).trans_eq (add_zero _))

/-- Proposition 27.21 (2): every subgradient KKT witness from clause `(1)` makes `xbar` a
minimizer of the weighted objective `x ↦ f(x) + ∑ i νbar_i g_i(x)`. The regularity and positivity
assumptions from clause `(1)` are redundant for this affine-tilt consequence, so the theorem uses
only the KKT owner itself. -/
theorem mem_argmin_convexInequalityLagrangianObjective_of_kkt
    {f : H → Set.Ioi (⊥ : EReal)}
    {g : Fin m → H → Set.Ioi (⊥ : EReal)}
    {xbar : H} {νbar : MultiplierSpace} {u : Fin m → H}
    (hKKT : ConvexInequalitySubgradientKKTSystem f g xbar νbar u) :
    xbar ∈ Argmin (convexInequalityLagrangianObjective f g νbar) := by
  rw [mem_argmin_iff, isMinOn_univ_iff]
  intro y
  change (f xbar : EReal) + ∑ i, (νbar i : EReal) * (g i xbar : EReal) ≤
    (f y : EReal) + ∑ i, (νbar i : EReal) * (g i y : EReal)
  rw [Finset.sum_eq_zero fun i _ ↦ hKKT.complementary_slackness i, add_zero]
  exact le_add_sum_of_kkt hKKT y

/-- Proposition 27.21 (3): if `f` and each `g_i` are Gâteaux differentiable at the feasible
effective-domain point `xbar`, then the subgradient characterization from clause `(1)` becomes the
explicit gradient KKT system `gradf = -∑ i, νbar_i • gradg_i` together with feasibility,
nonnegativity, and complementary slackness. As in clause `(1)`, the positivity hypothesis on the
number of constraints is redundant and omitted. -/
theorem mem_argmin_convexInequalityFeasibleSet_iff_exists_nonneg_multipliers_gradient_of_gateaux
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {g : Fin m → H → Set.Ioi (⊥ : EReal)} (hg : ∀ i : Fin m, g i ∈ Γ₀(H))
    (hslater : ConvexInequalitySlaterCondition f g)
    {xbar gradf : H}
    (hxbar : xbar ∈ effectiveDomain f)
    (hgradf :
      HasGateauxDerivativeAt
        (fun x : H ↦ (f x : EReal).toReal)
        (InnerProductSpace.toDualMap ℝ H gradf) xbar)
    {gradg : Fin m → H}
    (hgradg :
      ∀ i : Fin m,
        HasGateauxDerivativeAt
          (fun x : H ↦ (g i x : EReal).toReal)
          (InnerProductSpace.toDualMap ℝ H (gradg i)) xbar) :
    xbar ∈ Argmin[convexInequalityFeasibleSet g] f.asEReal ↔
      ∃ νbar : MultiplierSpace,
        ConvexInequalityGradientKKTSystem g xbar gradf gradg νbar := by
  rw [mem_argmin_convexInequalityFeasibleSet_iff_exists_nonneg_multipliers_subgradient_of_slater
    hf hg hslater]
  constructor
  · rintro ⟨νbar, u, hKKT⟩
    -- The constraints are differentiable at an interior point, so the subgradients are gradients.
    have hu : ∀ i, u i = gradg i := by
      intro i
      have hmem := hKKT.subgradient i
      rw [subdifferential_eq_singleton_of_hasGateauxDerivativeAt (g i) (hg i).2
        (mem_core_effectiveDomain_of_mem_interior (g i) (hslater.1 i (hKKT.feasible i)))
        (gradg i) (hgradg i)] at hmem
      exact Set.mem_singleton_iff.1 hmem
    have hstat := hKKT.stationarity
    simp only [hu] at hstat
    -- Either `gradf` is that subgradient, or `gradf = 0` and the multipliers can be taken `0`.
    rcases gateauxGradient_eq_or_eq_zero_of_mem_subdifferential f hf.2 hxbar gradf hgradf hstat
      with h | h
    · exact ⟨νbar, ⟨h, hKKT.nonneg, hKKT.feasible, hKKT.complementary_slackness⟩⟩
    · refine ⟨0, ⟨?_, fun i ↦ le_rfl, hKKT.feasible, fun i ↦ ?_⟩⟩
      · simp [h]
      · simp
  · rintro ⟨νbar, hKKT⟩
    refine ⟨νbar, gradg, ⟨hKKT.nonneg, fun i ↦ ?_, ?_, hKKT.feasible,
      hKKT.complementary_slackness⟩⟩
    · exact gateauxGradient_mem_subdifferential (g i) (hg i).2
        (interior_subset (hslater.1 i (hKKT.feasible i))) (gradg i) (hgradg i)
    · rw [← hKKT.stationarity]
      exact gateauxGradient_mem_subdifferential f hf.2 hxbar gradf hgradf

end ConvexInequalityConstraints

end ERealFunction
