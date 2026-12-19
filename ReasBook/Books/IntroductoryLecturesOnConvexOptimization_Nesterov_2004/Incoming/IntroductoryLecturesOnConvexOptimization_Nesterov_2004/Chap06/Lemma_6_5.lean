/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_18
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_27
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_38
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_22

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open Module LinearMap
open scoped BigOperators RealInnerProductSpace WithTopConvexAnalysis NormalCone
open scoped ConstrainedArgmin

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Lemma 6.5 lies in the affine variational-inequality / gap-function domain.

Sampled owner-style declarations:
- `AffineVariationalInequalityProblem.IsSolution` in `Chap06/Definition_6_17`, the chapter owner
  for the source-facing variational-inequality predicate;
- `AffineVariationalInequalityProblem.gapFunction` in `Chap06/Definition_6_18`, the chapter owner
  for the repository's affine-VI gap function on the feasible subtype;
- `IsMinOn` and `isMinOn_iff` in mathlib, the canonical minimizer owner used across the project;
- `argmin[Q]` in `Chap01/Definition_1_3_3`, the chapter minimizer-set owner derived from
  `IsMinOn`.

Best owner abstraction:
- source-facing: an explicit linear/inner-product specialization of Lemma 6.5;
- core/canonical: `problem.IsSolution wStar`, `problem.gapFunction`, and `IsMinOn`;
- bridge/view: the owner-level equivalence between the Chapter 6 solution predicate and
  minimizing the canonical gap function on the feasible subtype.

Primitive data:
- `problem : AffineVariationalInequalityProblem E`.

Derived API:
- the minimization statement `IsMinOn problem.gapFunction Set.univ wStar`;
- an attained-maximum companion for the defining payoff at each feasible base point in the
  finite-dimensional source setting;
- the zero-gap consequence at a solution or a minimizer.

Source/core/bridge triage:
- source-facing: Lemma 6.5 itself, stated with an explicit feasible set and linear operator;
- core/canonical in this file: `AffineVariationalInequalityProblem E`, `gapFunction`, and
  `IsMinOn`;
- bridge/view: the owner-level theorem below on the feasible subtype, together with the explicit
  inner-product specialization at the end of the file.

The repository's chapter owner `gapFunction` uses the internal bridge payoff `⟪B(v), w - v⟫`.
This file keeps that owner as an internal helper surface, while the explicit source-facing
specialization at the end uses the repaired payoff `⟪B(v), w - v⟫` from the semantic-defect
report.
-/

-- Semantic recall note: `lean_leansearch` did not surface a directly relevant variational-
-- inequality/gap-function theorem, so this file follows the local Chapter 6 owner API.

namespace AffineVariationalInequalityProblem

/-- Helper for Lemma 6.5: comparing the canonical gap payoff at a feasible point `v` with the
basepoint payoff at `w` isolates the nonnegative diagonal term of the linear part. -/
lemma payoff_eq_basepoint_sub_diagonal
    (problem : AffineVariationalInequalityProblem E) (w v : problem.feasibleSet) :
    problem v ((w : E) - (v : E)) =
      problem w ((w : E) - (v : E)) -
        problem.operator.linear ((w : E) - (v : E)) ((w : E) - (v : E)) := by
  let d : E := (w : E) - (v : E)
  -- Compare the affine values at `w` and `v` through the linear part evaluated on the displacement.
  have hlinear : problem.operator.linear d = problem (w : E) - problem (v : E) := by
    simpa [d, vsub_eq_sub] using problem.operator.linearMap_vsub (w : E) (v : E)
  have happly : problem.operator.linear d d = problem (w : E) d - problem (v : E) d := by
    simpa [d] using congrArg (fun f : Dual ℝ E ↦ f d) hlinear
  linarith

/-- Helper for Lemma 6.5: the affine rewrite gives the canonical pointwise lower bound by
discarding the nonnegative diagonal correction term. -/
lemma payoff_le_basepoint
    (problem : AffineVariationalInequalityProblem E) (w v : problem.feasibleSet) :
    problem v ((w : E) - (v : E)) ≤ problem w ((w : E) - (v : E)) := by
  let d : E := (w : E) - (v : E)
  -- The diagonal correction term is nonnegative by monotonicity of the linear part.
  have hdiag : 0 ≤ problem.operator.linear d d := problem.linear_nonnegative d
  have hrewrite := problem.payoff_eq_basepoint_sub_diagonal w v
  linarith

/-- Helper for Lemma 6.5: in the finite-dimensional source setting, the payoff supremum defining
the canonical gap function is attained by a feasible comparison point. -/
lemma exists_isGreatest_gap_payoff [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (w : problem.feasibleSet) :
    ∃ v : problem.feasibleSet,
      IsGreatest
        (Set.range (fun u : problem.feasibleSet ↦ problem (u : E) ((w : E) - (u : E))))
        (problem (v : E) ((w : E) - (v : E))) := by
  let f : E → ℝ := fun u ↦ problem u ((w : E) - u)
  -- Compactness of the feasible set is the finite-dimensional Heine-Borel input.
  have hcompact : IsCompact problem.feasibleSet := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    exact ⟨problem.feasibleSet_closed, problem.feasibleSet_bounded⟩
  have hnonempty : problem.feasibleSet.Nonempty := ⟨w, w.property⟩
  -- The payoff map is continuous because affine evaluation is continuous in finite dimension.
  have hcont : ContinuousOn f problem.feasibleSet := by
    let linearPart : E →ₗ[ℝ] Dual ℝ E := problem.operator.linear
    let bilinearPart : E →L[ℝ] E →L[ℝ] ℝ := linearPart.toContinuousBilinearMap
    have hbilinear : Continuous fun u : E ↦ bilinearPart u ((w : E) - u) := by
      exact bilinearPart.continuous.clm_apply (continuous_const.sub continuous_id)
    have hconstant : Continuous fun u : E ↦ problem 0 ((w : E) - u) := by
      exact (problem 0).continuous_of_finiteDimensional.comp (continuous_const.sub continuous_id)
    have hrepr :
        f = fun u : E ↦ bilinearPart u ((w : E) - u) + problem 0 ((w : E) - u) := by
      funext u
      -- Expand the affine map into its linear part plus the value at `0`.
      have hdecomp : problem u = linearPart u + problem 0 := by
        simpa using congrFun problem.operator.decomp u
      simpa [f, linearPart, bilinearPart] using
        congrArg (fun φ : Dual ℝ E ↦ φ ((w : E) - u)) hdecomp
    rw [hrepr]
    exact (hbilinear.add hconstant).continuousOn
  obtain ⟨x, hx, hxmax⟩ := hcompact.exists_isMaxOn hnonempty hcont
  have hxmax' : ∀ y ∈ problem.feasibleSet, f y ≤ f x := by
    simpa [IsMaxOn, IsMaxFilter] using hxmax
  refine ⟨⟨x, hx⟩, ?_⟩
  constructor
  · exact ⟨⟨x, hx⟩, rfl⟩
  · rintro y ⟨u, rfl⟩
    exact hxmax' u u.property

/-- Helper for Lemma 6.5: in the finite-dimensional source setting, the payoff range used in the
canonical gap function is bounded above because the defining maximum is attained. -/
lemma gap_payoff_range_bddAbove
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (w : problem.feasibleSet) :
    BddAbove (Set.range (fun v : problem.feasibleSet ↦ problem (v : E) ((w : E) - (v : E)))) := by
  -- The maximizing comparison point from `exists_isGreatest_gap_payoff` provides an upper bound.
  rcases problem.exists_isGreatest_gap_payoff w with ⟨v, hv⟩
  exact ⟨problem (v : E) ((w : E) - (v : E)), fun z hz ↦ hv.2 hz⟩

/-- Helper for Lemma 6.5: in the finite-dimensional source setting, the canonical gap function is
nonnegative at every feasible point because the feasible point itself contributes the value `0` to
the defining maximum/supremum. -/
lemma gapFunction_nonneg
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (w : problem.feasibleSet) :
    0 ≤ problem.gapFunction w := by
  rw [problem.gapFunction_def]
  -- The base point `w` is an admissible comparison point, and its payoff is exactly `0`.
  let payoffSet : Set ℝ :=
    Set.range fun v : problem.feasibleSet ↦ problem (v : E) ((w : E) - (v : E))
  have hbdd : BddAbove payoffSet := by
    simpa [payoffSet] using problem.gap_payoff_range_bddAbove w
  have hle :
      problem (w : E) ((w : E) - (w : E)) ≤ sSup payoffSet := by
    exact le_csSup hbdd (Set.mem_range_self w)
  simpa [payoffSet] using hle

/-- Every solution of an affine variational inequality problem has canonical gap value `0`. -/
theorem gapFunction_eq_zero_of_isSolution
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (wStar : problem.feasibleSet)
    (hsol : problem.IsSolution wStar) :
    problem.gapFunction wStar = 0 := by
  apply le_antisymm
  · rw [problem.gapFunction_def]
    -- Every admissible payoff is bounded above by the reversed VI value at `wStar`.
    let payoffSet : Set ℝ :=
      Set.range fun v : problem.feasibleSet ↦ problem (v : E) ((wStar : E) - (v : E))
    have hnonempty : payoffSet.Nonempty := ⟨_, Set.mem_range_self wStar⟩
    change sSup payoffSet ≤ (0 : ℝ)
    refine csSup_le hnonempty ?_
    rintro y ⟨v, rfl⟩
    have hbase_nonpos : problem (wStar : E) ((wStar : E) - (v : E)) ≤ 0 := by
      have hvi : 0 ≤ problem (wStar : E) ((v : E) - (wStar : E)) := hsol.2 v v.property
      have hneg :
          problem (wStar : E) ((wStar : E) - (v : E)) =
            -problem (wStar : E) ((v : E) - (wStar : E)) := by
        rw [show ((wStar : E) - (v : E)) = -((v : E) - (wStar : E)) by abel, map_neg]
      rw [hneg]
      exact neg_nonpos.mpr hvi
    exact (problem.payoff_le_basepoint wStar v).trans hbase_nonpos
  · exact problem.gapFunction_nonneg wStar

/-- Helper for Lemma 6.5: evaluating the affine operator on a convex combination in its first
argument interpolates the resulting scalar payoff affinely. -/
lemma payoff_first_arg_combo
    (problem : AffineVariationalInequalityProblem E) (w v : problem.feasibleSet) (t : ℝ) (h : E) :
    problem ((1 - t) • (w : E) + t • (v : E)) h =
      (1 - t) * problem (w : E) h + t * problem (v : E) h := by
  -- Rewrite the convex combination as an affine line map so the owner interpolation API applies.
  rw [← AffineMap.lineMap_apply_module]
  rw [problem.operator.apply_lineMap]
  rw [AffineMap.lineMap_apply_module]
  simp [smul_eq_mul]

/-- Helper for Lemma 6.5: if a feasible point fails the variational inequality, then a nearby
feasible comparison point contributes a strictly positive value to the gap supremum. -/
lemma exists_positive_gap_payoff_of_not_isSolution
    (problem : AffineVariationalInequalityProblem E) (w : problem.feasibleSet)
    (hnot : ¬ problem.IsSolution w) :
    ∃ u : problem.feasibleSet, 0 < problem u ((w : E) - (u : E)) := by
  -- Extract a feasible comparison point where the variational inequality is violated.
  have hviol : ¬ ∀ v ∈ problem.feasibleSet, 0 ≤ problem (w : E) (v - (w : E)) := by
    intro hvi
    exact hnot ⟨w.property, hvi⟩
  classical
  push Not at hviol
  rcases hviol with ⟨u, hu_mem, hu_neg⟩
  let uSub : problem.feasibleSet := ⟨u, hu_mem⟩
  let a : ℝ := problem (w : E) ((w : E) - u)
  let b : ℝ := problem u ((w : E) - u)
  have ha_pos : 0 < a := by
    -- Reversing the violated VI direction turns the negative residual into a positive one.
    dsimp [a]
    have hneg :
        problem (w : E) ((w : E) - u) =
          -problem (w : E) (u - (w : E)) := by
      rw [show ((w : E) - u) = -(u - (w : E)) by abel, map_neg]
    rw [hneg]
    exact neg_pos.mpr hu_neg
  let c : ℝ := a + |b|
  have hc_pos : 0 < c := by
    -- The control denominator stays positive because `a > 0`.
    dsimp [c]
    exact add_pos_of_pos_of_nonneg ha_pos (abs_nonneg b)
  let τ : ℝ := a / (2 * c)
  have hτ_pos : 0 < τ := by
    -- Choose a small positive interpolation parameter so the affine interpolation stays positive.
    dsimp [τ]
    positivity
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_of_lt hτ_pos
    · have hupper : a ≤ 2 * c := by
        dsimp [c]
        nlinarith [ha_pos, abs_nonneg b]
      have hc2_pos : 0 < 2 * c := by positivity
      exact (div_le_one hc2_pos).2 hupper
  let z : problem.feasibleSet :=
    ⟨AffineMap.lineMap (w : E) u τ, by
      simpa [AffineMap.lineMap_apply_module] using
        problem.feasibleSet_convex.lineMap_mem w.property hu_mem hτ_mem⟩
  have hz_diff : (w : E) - (z : E) = τ • ((w : E) - u) := by
    -- Moving from `w` toward `u` scales the displacement `w - u` by `τ`.
    simpa [z] using AffineMap.left_vsub_lineMap (w : E) u τ
  have hz_scale :
      problem (z : E) ((w : E) - (z : E)) =
        τ * problem (z : E) ((w : E) - u) := by
    -- The affine residual is linear in its second argument.
    rw [hz_diff]
    simp [smul_eq_mul]
  have hz_combo :
      problem (z : E) ((w : E) - u) = (1 - τ) * a + τ * b := by
    -- Interpolate the first argument affinely while keeping the second argument fixed.
    simpa [z, uSub, a, b, AffineMap.lineMap_apply_module] using
      problem.payoff_first_arg_combo w uSub τ ((w : E) - u)
  have hmix_pos : 0 < (1 - τ) * a + τ * b := by
    -- The choice of `τ` makes the negative `b` contribution too small to cancel the positive `a`.
    have hb_lower : -|b| ≤ b := neg_abs_le b
    have hτ_nonneg : 0 ≤ τ := le_of_lt hτ_pos
    have hlower :
        a - τ * c ≤ (1 - τ) * a + τ * b := by
      dsimp [c]
      nlinarith
    have hτc : τ * c = a / 2 := by
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      dsimp [τ]
      field_simp [hc_ne]
    have hhalf_pos : 0 < a / 2 := by positivity
    have hhalf_le : a / 2 ≤ (1 - τ) * a + τ * b := by
      nlinarith [hlower, hτc]
    exact lt_of_lt_of_le hhalf_pos hhalf_le
  refine ⟨z, ?_⟩
  -- The scaled affine interpolation now yields a strictly positive canonical payoff.
  rw [hz_scale, hz_combo]
  exact mul_pos hτ_pos hmix_pos

/-- Helper for Lemma 6.5: zero gap is equivalent to the source-facing variational-inequality
solution predicate. -/
lemma isSolution_iff_gapFunction_eq_zero
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (w : problem.feasibleSet) :
    problem.IsSolution w ↔ problem.gapFunction w = 0 := by
  constructor
  · intro hsol
    -- The forward implication is the previously established zero-gap theorem for actual solutions.
    exact problem.gapFunction_eq_zero_of_isSolution w hsol
  · intro hgap
    by_contra hnot
    rcases problem.exists_positive_gap_payoff_of_not_isSolution w hnot with ⟨u, hu_pos⟩
    have hu_le : problem (u : E) ((w : E) - (u : E)) ≤ problem.gapFunction w := by
      -- Any feasible comparison payoff is bounded above by the defining supremum of `gapFunction`.
      rw [problem.gapFunction_def]
      exact le_csSup (problem.gap_payoff_range_bddAbove w) ⟨u, rfl⟩
    linarith

/-- Helper for Lemma 6.5: for a fixed ambient base point `w`, the canonical owner payoff
`v ↦ problem v (w - v)` is concave on the feasible set. -/
lemma payoff_concaveOn
    (problem : AffineVariationalInequalityProblem E) (w : E) :
    ConcaveOn ℝ problem.feasibleSet (fun v : E ↦ problem v (w - v)) := by
  rw [concaveOn_iff_forall_pos]
  constructor
  · exact problem.feasibleSet_convex
  · intro x hx y hy a b ha hb hab
    let xSub : problem.feasibleSet := ⟨x, hx⟩
    let ySub : problem.feasibleSet := ⟨y, hy⟩
    let z : E := AffineMap.lineMap x y b
    have hcoeff : a = 1 - b := by linarith
    have hz : z ∈ problem.feasibleSet := by
      -- The convex feasible set contains every strict convex combination of feasible points.
      refine problem.feasibleSet_convex.lineMap_mem hx hy ?_
      constructor
      · linarith
      · linarith
    let zSub : problem.feasibleSet := ⟨z, hz⟩
    have hwz :
        w - z = AffineMap.lineMap (w - x) (w - y) b := by
      -- Translating by the fixed base point `w` commutes with the affine line map.
      simpa [z] using AffineMap.vsub_lineMap w x y b
    have hz_linear :
        problem (zSub : E) (w - z) =
          (1 - b) * problem (zSub : E) (w - x) +
            b * problem (zSub : E) (w - y) := by
      -- Expand the second argument through the affine interpolation formula.
      rw [hwz, AffineMap.lineMap_apply_module]
      simp [smul_eq_mul]
    have hx_combo :
        problem (zSub : E) (w - x) =
          (1 - b) * problem (xSub : E) (w - x) +
            b * problem (ySub : E) (w - x) := by
      -- Interpolate the first argument while keeping `w - x` fixed.
      simpa [z, zSub, AffineMap.lineMap_apply_module] using
        problem.payoff_first_arg_combo xSub ySub b (w - x)
    have hy_combo :
        problem (zSub : E) (w - y) =
          (1 - b) * problem (xSub : E) (w - y) +
            b * problem (ySub : E) (w - y) := by
      -- Interpolate the first argument while keeping `w - y` fixed.
      simpa [z, zSub, AffineMap.lineMap_apply_module] using
        problem.payoff_first_arg_combo xSub ySub b (w - y)
    have hcross :
        problem (xSub : E) (w - x) + problem (ySub : E) (w - y) ≤
          problem (xSub : E) (w - y) + problem (ySub : E) (w - x) := by
      -- The cross terms dominate the diagonal terms by monotonicity of the linear part.
      let d : E := y - x
      have hrewrite :
          problem.operator.linear d d =
            problem (ySub : E) (y - x) - problem (xSub : E) (y - x) := by
        simpa [d] using congrArg (fun f : Dual ℝ E ↦ f d) (problem.operator.linearMap_vsub y x)
      have hdiag :
          0 ≤ problem (ySub : E) (y - x) - problem (xSub : E) (y - x) := by
        rw [← hrewrite]
        exact problem.linear_nonnegative d
      have hx_shift :
          problem (xSub : E) (w - y) =
            problem (xSub : E) (w - x) - problem (xSub : E) (y - x) := by
        have hdecomp : w - y = (w - x) - (y - x) := by
          simp [sub_eq_add_neg, add_left_comm, add_assoc]
        rw [hdecomp, map_sub]
      have hy_shift :
          problem (ySub : E) (w - x) =
            problem (ySub : E) (w - y) + problem (ySub : E) (y - x) := by
        have hdecomp : w - x = (w - y) + (y - x) := by
          simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
        rw [hdecomp, map_add]
      linarith
    have hstep :
        a * problem (xSub : E) (w - x) + b * problem (ySub : E) (w - y) ≤
          problem (zSub : E) (w - z) := by
      -- After expanding both interpolations, the cross terms are bounded below by the diagonal sum.
      rw [hz_linear, hx_combo, hy_combo]
      have h_one_sub_b : 0 ≤ 1 - b := by linarith
      have hcross' :
          (1 - b) * b * (problem (xSub : E) (w - x) + problem (ySub : E) (w - y)) ≤
            (1 - b) * b * (problem (xSub : E) (w - y) + problem (ySub : E) (w - x)) := by
        gcongr
      rw [hcoeff]
      nlinarith [hcross']
    have hz_eq_combo : z = a • x + b • y := by
      dsimp [z]
      rw [AffineMap.lineMap_apply_module, hcoeff]
    simpa [xSub, ySub, zSub, hz_eq_combo] using hstep

/-- Helper for Lemma 6.5: the hard reverse direction reduces to showing that the global infimum
of the canonical gap function is `0`. -/
lemma iInf_gapFunction_eq_zero
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) :
    (⨅ w : problem.feasibleSet, problem.gapFunction w) = 0 := by
  by_cases hne : Nonempty problem.feasibleSet
  · letI : Nonempty problem.feasibleSet := hne
    have hfeas_nonempty : problem.feasibleSet.Nonempty := by
      rcases hne with ⟨w⟩
      exact ⟨w, w.property⟩
    have hcompact : IsCompact problem.feasibleSet := by
      -- Finite-dimensional Heine-Borel makes the feasible set compact.
      rw [Metric.isCompact_iff_isClosed_bounded]
      exact ⟨problem.feasibleSet_closed, problem.feasibleSet_bounded⟩
    have hfy :
        ∀ y ∈ problem.feasibleSet,
          LowerSemicontinuousOn (fun x : E ↦ problem y (x - y)) problem.feasibleSet := by
      intro y hy
      -- For fixed `y`, the payoff is continuous, hence lower semicontinuous.
      let hyCont : Continuous fun x : E ↦ problem y (x - y) :=
        (problem y).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
      exact ContinuousOn.lowerSemicontinuousOn hyCont.continuousOn
    have hfy' :
        ∀ y ∈ problem.feasibleSet,
          QuasiconvexOn ℝ problem.feasibleSet (fun x : E ↦ problem y (x - y)) := by
      intro y hy
      -- For fixed `y`, the payoff is affine in `x`, hence convex and therefore quasiconvex.
      let shift : E →ᵃ[ℝ] E := AffineMap.id ℝ E - AffineMap.const ℝ E y
      have hconv_univ :
          ConvexOn ℝ Set.univ (fun x : E ↦ problem y (x - y)) := by
        simpa [shift] using! ((problem y).convexOn convex_univ).comp_affineMap shift
      exact (hconv_univ.subset (Set.subset_univ _) problem.feasibleSet_convex).quasiconvexOn
    have hfx :
        ∀ x ∈ problem.feasibleSet,
          UpperSemicontinuousOn (fun y : E ↦ problem y (x - y)) problem.feasibleSet := by
      intro x hx
      -- For fixed `x`, the payoff is continuous in `y`, hence upper semicontinuous.
      let linearPart : E →ₗ[ℝ] Dual ℝ E := problem.operator.linear
      let bilinearPart : E →L[ℝ] E →L[ℝ] ℝ := linearPart.toContinuousBilinearMap
      have hbilinear :
          Continuous fun y : E ↦ bilinearPart y (x - y) := by
        exact bilinearPart.continuous.clm_apply (continuous_const.sub continuous_id)
      have hconstant :
          Continuous fun y : E ↦ problem 0 (x - y) := by
        exact (problem 0).continuous_of_finiteDimensional.comp (continuous_const.sub continuous_id)
      have hrepr :
          (fun y : E ↦ problem y (x - y)) =
            fun y : E ↦ bilinearPart y (x - y) + problem 0 (x - y) := by
        funext y
        have hdecomp : problem y = linearPart y + problem 0 := by
          simpa using congrFun problem.operator.decomp y
        simpa [linearPart, bilinearPart] using
          congrArg (fun φ : Dual ℝ E ↦ φ (x - y)) hdecomp
      rw [hrepr]
      exact ContinuousOn.upperSemicontinuousOn (hbilinear.add hconstant).continuousOn
    have hfx' :
        ∀ x ∈ problem.feasibleSet,
          QuasiconcaveOn ℝ problem.feasibleSet (fun y : E ↦ problem y (x - y)) := by
      intro x hx
      -- Concavity of the source payoff is the quasiconcavity input for Sion.
      exact (problem.payoff_concaveOn x).quasiconcaveOn
    obtain ⟨w0, hw0, v0, hv0, hsaddle⟩ :=
      Sion.exists_isSaddlePointOn
        hfeas_nonempty
        problem.feasibleSet_convex
        hcompact
        hfy
        hfy'
        problem.feasibleSet_convex
        hfeas_nonempty
        hcompact
        hfx
        hfx'
    have hw0_nonpos : problem.gapFunction ⟨w0, hw0⟩ ≤ 0 := by
      -- The saddle point gives a feasible `v0` maximizing the payoff at `w0`, and comparing with
      -- the diagonal value at `(v0, v0)` forces that maximum to be nonpositive.
      rw [problem.gapFunction_def]
      have hmax : ∀ v ∈ problem.feasibleSet, problem v (w0 - v) ≤ problem v0 (w0 - v0) := by
        intro v hv
        exact hsaddle w0 hw0 v hv
      have hdiag : problem v0 (w0 - v0) ≤ 0 := by
        simpa using hsaddle v0 hv0 v0 hv0
      refine csSup_le ?_ ?_
      · exact ⟨_, Set.mem_range_self ⟨w0, hw0⟩⟩
      · rintro y ⟨v, rfl⟩
        exact (hmax v v.property).trans hdiag
    have hbelow : BddBelow (Set.range fun w : problem.feasibleSet ↦ problem.gapFunction w) := by
      refine ⟨0, ?_⟩
      rintro y ⟨w, rfl⟩
      exact problem.gapFunction_nonneg w
    refine le_antisymm ?_ ?_
    · exact (ciInf_le hbelow ⟨w0, hw0⟩).trans hw0_nonpos
    · exact le_ciInf fun w ↦ problem.gapFunction_nonneg w
  · letI : IsEmpty problem.feasibleSet := not_nonempty_iff.mp hne
    -- On the empty feasible subtype, indexed infima over `ℝ` reduce to `0`.
    simp

/-- Helper for Lemma 6.5: on the Chapter 6 owner, a feasible point solves the affine variational
inequality problem exactly when it minimizes the canonical gap function on the feasible subtype. -/
theorem isSolution_iff_isMinOn_gapFunction
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (wStar : problem.feasibleSet) :
    problem.IsSolution wStar ↔ IsMinOn problem.gapFunction Set.univ wStar := by
  constructor
  · intro hsol
    -- A zero gap at `wStar` and nonnegativity everywhere else give the minimizing property.
    refine isMinOn_univ_iff.mpr ?_
    intro w
    rw [problem.gapFunction_eq_zero_of_isSolution wStar hsol]
    exact problem.gapFunction_nonneg w
  · intro hmin
    -- The reverse implication factors through the zero-gap characterization.
    have hzero : problem.gapFunction wStar = 0 := by
      letI : Nonempty problem.feasibleSet := ⟨wStar⟩
      rw [← problem.iInf_gapFunction_eq_zero]
      have hbelow : BddBelow (Set.range fun w : problem.feasibleSet ↦ problem.gapFunction w) := by
        refine ⟨0, ?_⟩
        rintro y ⟨w, rfl⟩
        exact problem.gapFunction_nonneg w
      have hmin' : ∀ w : problem.feasibleSet, problem.gapFunction wStar ≤ problem.gapFunction w :=
        isMinOn_univ_iff.mp hmin
      exact le_antisymm
        (le_ciInf hmin')
        (show
            (⨅ w : problem.feasibleSet, problem.gapFunction w) ≤
              problem.gapFunction wStar from
          ciInf_le hbelow wStar)
    exact (problem.isSolution_iff_gapFunction_eq_zero wStar).2
      hzero

/-- Helper for Lemma 6.5: once the infimum of the canonical gap function is known to be `0`, every
whole-set minimizer has zero gap. -/
lemma gapFunction_eq_zero_of_isMinOn_aux
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (wStar : problem.feasibleSet)
    (hmin : IsMinOn problem.gapFunction Set.univ wStar) :
    problem.gapFunction wStar = 0 := by
  -- Compare the minimizing value with the global infimum, which the previous helper identifies.
  letI : Nonempty problem.feasibleSet := ⟨wStar⟩
  rw [← problem.iInf_gapFunction_eq_zero]
  have hbelow : BddBelow (Set.range fun w : problem.feasibleSet ↦ problem.gapFunction w) := by
    refine ⟨0, ?_⟩
    rintro y ⟨w, rfl⟩
    exact problem.gapFunction_nonneg w
  have hmin' : ∀ w : problem.feasibleSet, problem.gapFunction wStar ≤ problem.gapFunction w := by
    exact isMinOn_univ_iff.mp hmin
  exact le_antisymm
    (le_ciInf hmin')
    (show
        (⨅ w : problem.feasibleSet, problem.gapFunction w) ≤ problem.gapFunction wStar from
      ciInf_le hbelow wStar)

/-- Every minimizer of the canonical gap function has gap value `0`. -/
theorem gapFunction_eq_zero_of_isMinOn
    [FiniteDimensional ℝ E]
    (problem : AffineVariationalInequalityProblem E) (wStar : problem.feasibleSet)
    (hmin : IsMinOn problem.gapFunction Set.univ wStar) :
    problem.gapFunction wStar = 0 := by
  -- This theorem is the public corollary of the infimum-zero helper.
  exact problem.gapFunction_eq_zero_of_isMinOn_aux wStar hmin

end AffineVariationalInequalityProblem

/-- Helper for Lemma 6.5: the source-facing attainment hypothesis `hψmax` identifies the displayed
supremum with the value of the payoff `v ↦ ⟪B(v), w - v⟫` at a feasible maximizer. -/
theorem explicitGapFunction_eq_maxValue
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (w : Q) :
    ∃ v : Q,
      sSup
          (Set.range fun u : Q ↦
            inner ℝ (B (u : E)) ((w : E) - (u : E))) =
        inner ℝ (B (v : E)) ((w : E) - (v : E)) := by
  -- Unpack the maximizer supplied by `hψmax` and rewrite the displayed supremum through it.
  rcases hψmax w with ⟨v, hv⟩
  exact ⟨v, hv.csSup_eq⟩

/-- Helper for Lemma 6.5: rewriting the explicit payoff at `v` against the base point `w`
isolates the monotone diagonal term `⟪B (w - v), w - v⟫`. -/
lemma explicitPayoff_eq_basepoint_sub_diagonal
    [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (w v : E) :
    inner ℝ (B v) (w - v) =
      inner ℝ (B w) (w - v) - inner ℝ (B (w - v)) (w - v) := by
  -- Evaluate `B (w - v)` on the displacement `w - v` and expand the first argument linearly.
  have happly :
      inner ℝ (B (w - v)) (w - v) =
        inner ℝ (B w) (w - v) - inner ℝ (B v) (w - v) := by
    simpa [inner_sub_left] using
      congrArg (fun z : E ↦ inner ℝ z (w - v)) (B.map_sub w v)
  linarith

/-- Helper for Lemma 6.5: monotonicity of `B` bounds every explicit payoff by the basepoint
payoff at the same displacement. -/
lemma explicitPayoff_le_basepoint
    [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (hBmono : ∀ h : E, 0 ≤ inner ℝ (B h) h) (w v : E) :
    inner ℝ (B v) (w - v) ≤ inner ℝ (B w) (w - v) := by
  -- The diagonal term from the previous rewrite is nonnegative by the monotonicity hypothesis.
  have hdiag : 0 ≤ inner ℝ (B (w - v)) (w - v) := hBmono (w - v)
  have hrewrite := explicitPayoff_eq_basepoint_sub_diagonal B w v
  linarith

/-- Helper for Lemma 6.5: the pointwise maximizer hypothesis `hψmax` bounds the explicit payoff
range above, so the displayed supremum is a genuine real number. -/
lemma explicitGapFunction_range_bddAbove
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (w : Q) :
    BddAbove
      (Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((w : E) - (v : E))) := by
  -- The maximizing comparison point produced by `hψmax` is an upper bound for the whole range.
  rcases hψmax w with ⟨v, hv⟩
  exact ⟨_, fun y hy ↦ hv.2 hy⟩

/-- Helper for Lemma 6.5: the explicit gap is always nonnegative because the base point itself
contributes the value `0` to the displayed supremum. -/
lemma explicitGapFunction_nonneg
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (w : Q) :
    0 ≤
      sSup
        (Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((w : E) - (v : E))) := by
  -- Insert the feasible point `w` itself into the supremum formula.
  let payoffSet : Set ℝ :=
    Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((w : E) - (v : E))
  have hbdd : BddAbove payoffSet := by
    simpa [payoffSet] using explicitGapFunction_range_bddAbove Q B hψmax w
  have hle : inner ℝ (B (w : E)) ((w : E) - (w : E)) ≤ sSup payoffSet := by
    exact le_csSup hbdd (Set.mem_range_self w)
  simpa [payoffSet] using hle

/-- Helper for Lemma 6.5: replacing the base point by a feasible line-map point makes the explicit
gap at most the corresponding convex combination of the endpoint gap values. -/
lemma explicitGapFunction_le_combo_of_eq_lineMap
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (w u z : Q) {t : ℝ}
    (hz : (z : E) = AffineMap.lineMap (w : E) (u : E) t)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sSup
        (Set.range fun v : Q ↦
          inner ℝ (B (v : E)) ((z : E) - (v : E))) ≤
      (1 - t) *
          sSup
            (Set.range fun v : Q ↦
              inner ℝ (B (v : E)) ((w : E) - (v : E))) +
        t *
          sSup
            (Set.range fun v : Q ↦
              inner ℝ (B (v : E)) ((u : E) - (v : E))) := by
  let payoffSetW : Set ℝ :=
    Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((w : E) - (v : E))
  let payoffSetU : Set ℝ :=
    Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((u : E) - (v : E))
  let payoffSetZ : Set ℝ :=
    Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((z : E) - (v : E))
  have hbddW : BddAbove payoffSetW := by
    simpa [payoffSetW] using explicitGapFunction_range_bddAbove Q B hψmax w
  have hbddU : BddAbove payoffSetU := by
    simpa [payoffSetU] using explicitGapFunction_range_bddAbove Q B hψmax u
  have hnonempty : payoffSetZ.Nonempty := ⟨_, Set.mem_range_self w⟩
  have h_one_sub_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  -- Control every comparison payoff at `z` by the endpoint suprema and then pass to `sSup`.
  refine csSup_le hnonempty ?_
  rintro y ⟨v, rfl⟩
  have hw_le : inner ℝ (B (v : E)) ((w : E) - (v : E)) ≤ sSup payoffSetW := by
    exact le_csSup hbddW ⟨v, rfl⟩
  have hu_le : inner ℝ (B (v : E)) ((u : E) - (v : E)) ≤ sSup payoffSetU := by
    exact le_csSup hbddU ⟨v, rfl⟩
  have hsplit :
      inner ℝ (B (v : E)) ((z : E) - (v : E)) =
        (1 - t) * inner ℝ (B (v : E)) ((w : E) - (v : E)) +
          t * inner ℝ (B (v : E)) ((u : E) - (v : E)) := by
    rw [hz, AffineMap.lineMap_apply_module]
    have hvec :
        (1 - t) • ((w : E) - (v : E)) + t • ((u : E) - (v : E)) =
          ((1 - t) • (w : E) + t • (u : E)) - (v : E) := by
      calc
        (1 - t) • ((w : E) - (v : E)) + t • ((u : E) - (v : E))
            = ((1 - t) • (w : E) + t • (u : E)) - ((1 - t) • (v : E) + t • (v : E)) := by
                rw [smul_sub, smul_sub]
                abel
        _ = ((1 - t) • (w : E) + t • (u : E)) - (v : E) := by
              congr 1
              calc
                (1 - t) • (v : E) + t • (v : E) = ((1 - t) + t) • (v : E) := by
                  rw [add_smul]
                _ = (1 : ℝ) • (v : E) := by ring_nf
                _ = v := by simp
    rw [← hvec, inner_add_right]
    let L : E →ₗ[ℝ] ℝ := (innerₗ E) (B (v : E))
    change L ((1 - t) • ((w : E) - (v : E))) + L (t • ((u : E) - (v : E))) =
      (1 - t) * L ((w : E) - (v : E)) + t * L ((u : E) - (v : E))
    rw [LinearMap.map_smul, LinearMap.map_smul]
    ring
  change inner ℝ (B (v : E)) ((z : E) - (v : E)) ≤
      (1 - t) * sSup payoffSetW + t * sSup payoffSetU
  rw [hsplit]
  have hleft :
      (1 - t) * inner ℝ (B (v : E)) ((w : E) - (v : E)) ≤
        (1 - t) * sSup payoffSetW := by
    exact mul_le_mul_of_nonneg_left hw_le h_one_sub_nonneg
  have hright :
      t * inner ℝ (B (v : E)) ((u : E) - (v : E)) ≤
        t * sSup payoffSetU := by
    exact mul_le_mul_of_nonneg_left hu_le ht.1
  exact add_le_add hleft hright

/-- Helper for Lemma 6.5: the explicit gap surface is convex on `Q`, because every feasible
segment value is controlled by the corresponding convex combination of the endpoint gap values. -/
lemma explicitGapFunction_convexOn
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (hQconv : Convex ℝ Q) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E)))) :
    ConvexOn ℝ Q
      (fun w : E ↦
        sSup
          (Set.range fun v : Q ↦ inner ℝ (B (v : E)) (w - (v : E)))) := by
  rw [convexOn_iff_forall_pos]
  constructor
  · exact hQconv
  · intro x hx y hy a b ha hb hab
    let xSub : Q := ⟨x, hx⟩
    let ySub : Q := ⟨y, hy⟩
    let z : Q :=
      ⟨AffineMap.lineMap x y b, by
        -- The feasible set stays closed under the segment from `x` to `y`.
        simpa [AffineMap.lineMap_apply_module] using
          hQconv.lineMap_mem hx hy ⟨le_of_lt hb, by linarith⟩⟩
    have hz : (z : E) = AffineMap.lineMap x y b := rfl
    have hcombo :=
      explicitGapFunction_le_combo_of_eq_lineMap Q B hψmax xSub ySub z hz
        ⟨le_of_lt hb, by linarith⟩
    have hab' : a = 1 - b := by linarith
    -- Rewrite the line-map parameterization back to the `a • x + b • y` convex-combination form.
    simpa [xSub, ySub, z, AffineMap.lineMap_apply_module, hab'] using hcombo

/-- Helper for Lemma 6.5: if `v` is active in the explicit supremum at `wStar`, then the affine
slice with slope `B v` is a constrained subgradient of the explicit gap surface at `wStar`. -/
lemma activeExplicitGradient_mem_subdifferentialWithin
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    {wStar v : Q}
    (hv :
      IsGreatest
        (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((wStar : E) - (u : E)))
        (inner ℝ (B (v : E)) ((wStar : E) - (v : E)))) :
    B (v : E) ∈
      subdifferentialWithin Q
        ((fun w : E ↦
          sSup
            (Set.range fun u : Q ↦ inner ℝ (B (u : E)) (w - (u : E)))) : E → ℝ)
        (wStar : E) := by
  rw [mem_subdifferentialWithin_iff]
  refine ⟨wStar.property, ?_⟩
  intro y hy
  let ySub : Q := ⟨y, hy⟩
  have hy_le :
      inner ℝ (B (v : E)) (y - (v : E)) ≤
        sSup
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) (y - (u : E))) := by
    exact le_csSup (explicitGapFunction_range_bddAbove Q B hψmax ySub) ⟨v, rfl⟩
  have hv_eq :
      sSup
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((wStar : E) - (u : E))) =
        inner ℝ (B (v : E)) ((wStar : E) - (v : E)) :=
    hv.csSup_eq
  have hsplit :
      inner ℝ (B (v : E)) (y - (v : E)) =
        inner ℝ (B (v : E)) ((wStar : E) - (v : E)) +
          inner ℝ (B (v : E)) (y - (wStar : E)) := by
    have hdecomp :
        y - (v : E) = ((wStar : E) - (v : E)) + (y - (wStar : E)) := by
      abel
    rw [hdecomp, inner_add_right]
  -- Compare the active affine slice with the explicit supremum at `y`, then rewrite the
  -- base-point slice value through activity at `wStar`.
  calc
    sSup
        (Set.range fun u : Q ↦ inner ℝ (B (u : E)) (y - (u : E)))
        ≥ inner ℝ (B (v : E)) (y - (v : E)) := hy_le
    _ = inner ℝ (B (v : E)) ((wStar : E) - (v : E)) +
          inner ℝ (B (v : E)) (y - (wStar : E)) := hsplit
    _ =
        sSup
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((wStar : E) - (u : E))) +
          inner ℝ (B (v : E)) (y - (wStar : E)) := by
            rw [hv_eq]

/-- Helper for Lemma 6.5: a maximizer at `w` still gives a concrete lower bound for the explicit
gap at any feasible point on the segment from `w` to that maximizer. -/
lemma explicitGapFunction_lineMap_lowerBound_of_isGreatest
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (w v z : Q) {t : ℝ}
    (hv :
      IsGreatest
        (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
        (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (hz : (z : E) = AffineMap.lineMap (w : E) (v : E) t) :
    (1 - t) * inner ℝ (B (v : E)) ((w : E) - (v : E)) ≤
      sSup
        (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((z : E) - (u : E))) := by
  let payoffSetZ : Set ℝ :=
    Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((z : E) - (u : E))
  have hbddZ : BddAbove payoffSetZ := by
    simpa [payoffSetZ] using explicitGapFunction_range_bddAbove Q B hψmax z
  have hle :
      inner ℝ (B (v : E)) ((z : E) - (v : E)) ≤ sSup payoffSetZ := by
    exact le_csSup hbddZ ⟨v, rfl⟩
  have hvalue :
      inner ℝ (B (v : E)) ((z : E) - (v : E)) =
        (1 - t) * inner ℝ (B (v : E)) ((w : E) - (v : E)) := by
    rw [hz]
    have hvsub :
        AffineMap.lineMap (w : E) (v : E) t - (v : E) =
          (1 - t) • ((w : E) - (v : E)) := by
      simpa using AffineMap.lineMap_vsub_right (w : E) (v : E) t
    rw [hvsub]
    let L : E →ₗ[ℝ] ℝ := (innerₗ E) (B (v : E))
    change L ((1 - t) • ((w : E) - (v : E))) = (1 - t) * L ((w : E) - (v : E))
    rw [LinearMap.map_smul]
    ring
  rw [← hvalue]
  exact hle

/-- Helper for Lemma 6.5: every source-facing solution has explicit gap value `0`. -/
lemma explicitGapFunction_eq_zero_of_isSolutionAux
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (B : E →ₗ[ℝ] E)
    (hBmono : ∀ h : E, 0 ≤ inner ℝ (B h) h)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (wStar : Q)
    (hsol : ∀ v ∈ Q, 0 ≤ inner ℝ (B (wStar : E)) (v - (wStar : E))) :
    sSup
      (Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((wStar : E) - (v : E))) = 0 := by
  apply le_antisymm
  · let payoffSet : Set ℝ :=
      Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((wStar : E) - (v : E))
    -- Every explicit payoff is bounded above by the reversed VI value at `wStar`.
    change sSup payoffSet ≤ (0 : ℝ)
    have hnonempty : payoffSet.Nonempty := ⟨_, Set.mem_range_self wStar⟩
    refine csSup_le hnonempty ?_
    rintro y ⟨v, rfl⟩
    have hbase_nonpos : inner ℝ (B (wStar : E)) ((wStar : E) - (v : E)) ≤ 0 := by
      have hvi : 0 ≤ inner ℝ (B (wStar : E)) ((v : E) - (wStar : E)) := hsol v v.property
      have hneg :
          inner ℝ (B (wStar : E)) ((wStar : E) - (v : E)) =
            -inner ℝ (B (wStar : E)) ((v : E) - (wStar : E)) := by
        rw [show ((wStar : E) - (v : E)) = -((v : E) - (wStar : E)) by abel, inner_neg_right]
      rw [hneg]
      exact neg_nonpos.mpr hvi
    exact (explicitPayoff_le_basepoint B hBmono (wStar : E) (v : E)).trans hbase_nonpos
  · exact explicitGapFunction_nonneg Q B hψmax wStar

/-- Helper for Lemma 6.5: evaluating `B` on a convex combination in its first argument
interpolates the resulting explicit payoff affinely. -/
lemma explicitPayoff_first_arg_combo
    [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (w v : E) (t : ℝ) (h : E) :
    inner ℝ (B ((1 - t) • w + t • v)) h =
      (1 - t) * inner ℝ (B w) h + t * inner ℝ (B v) h := by
  -- Expand the first argument through linearity of `B` and bilinearity of the inner product.
  rw [real_inner_comm, real_inner_comm h (B w), real_inner_comm h (B v)]
  let L : E →ₗ[ℝ] ℝ := (innerₗ E) h
  change L (B ((1 - t) • w + t • v)) = (1 - t) * L (B w) + t * L (B v)
  rw [map_add, map_smul, map_smul, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul]
  simp [L, innerₗ_apply_apply]

/-- Helper for Lemma 6.5: if the explicit variational inequality fails at `w`, then a nearby
feasible point contributes a strictly positive explicit payoff. -/
lemma exists_positive_explicitPayoff_of_not_isSolution
    [InnerProductSpace ℝ E]
    (Q : Set E) (hQconv : Convex ℝ Q) (B : E →ₗ[ℝ] E)
    (w : Q)
    (hnot : ¬ ∀ v ∈ Q, 0 ≤ inner ℝ (B (w : E)) (v - (w : E))) :
    ∃ u : Q, 0 < inner ℝ (B (u : E)) ((w : E) - (u : E)) := by
  -- Extract a feasible comparison point where the explicit variational inequality is violated.
  classical
  push Not at hnot
  rcases hnot with ⟨u, hu_mem, hu_neg⟩
  let uSub : Q := ⟨u, hu_mem⟩
  let a : ℝ := inner ℝ (B (w : E)) ((w : E) - u)
  let b : ℝ := inner ℝ (B u) ((w : E) - u)
  have ha_pos : 0 < a := by
    -- Reversing the violated inequality turns the residual at `u` into a positive quantity.
    dsimp [a]
    have hneg :
        inner ℝ (B (w : E)) ((w : E) - u) =
          -inner ℝ (B (w : E)) (u - (w : E)) := by
      rw [show ((w : E) - u) = -(u - (w : E)) by abel, inner_neg_right]
    rw [hneg]
    exact neg_pos.mpr hu_neg
  let c : ℝ := a + |b|
  have hc_pos : 0 < c := by
    -- The denominator controlling the interpolation scale stays positive because `a > 0`.
    dsimp [c]
    exact add_pos_of_pos_of_nonneg ha_pos (abs_nonneg b)
  let τ : ℝ := a / (2 * c)
  have hτ_pos : 0 < τ := by
    -- Choose a small positive interpolation parameter that keeps the later affine estimate strict.
    dsimp [τ]
    positivity
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact le_of_lt hτ_pos
    · have hupper : a ≤ 2 * c := by
        dsimp [c]
        nlinarith [ha_pos, abs_nonneg b]
      have hc2_pos : 0 < 2 * c := by
        positivity
      exact (div_le_one hc2_pos).2 hupper
  let z : Q :=
    ⟨AffineMap.lineMap (w : E) u τ, by
      simpa [AffineMap.lineMap_apply_module] using hQconv.lineMap_mem w.property hu_mem hτ_mem⟩
  have hz_diff : (w : E) - (z : E) = τ • ((w : E) - u) := by
    -- Moving from `w` toward `u` scales the displacement `w - u` by the chosen parameter `τ`.
    simpa [z] using AffineMap.left_vsub_lineMap (w : E) u τ
  have hz_scale :
      inner ℝ (B (z : E)) ((w : E) - (z : E)) =
        τ * inner ℝ (B (z : E)) ((w : E) - u) := by
    -- The explicit payoff is linear in its second argument.
    rw [hz_diff]
    let L : E →ₗ[ℝ] ℝ := (innerₗ E) (B (z : E))
    change L (τ • ((w : E) - u)) = τ * L ((w : E) - u)
    rw [LinearMap.map_smul]
    simpa [smul_eq_mul]
  have hz_combo :
      inner ℝ (B (z : E)) ((w : E) - u) = (1 - τ) * a + τ * b := by
    -- Interpolate the first argument affinely while keeping the displacement fixed.
    simpa [z, uSub, a, b, AffineMap.lineMap_apply_module] using
      explicitPayoff_first_arg_combo B (w : E) u τ ((w : E) - u)
  have hmix_pos : 0 < (1 - τ) * a + τ * b := by
    -- The negative `b` contribution is too small to cancel the positive term coming from `a`.
    have hb_lower : -|b| ≤ b := neg_abs_le b
    have hlower :
        a - τ * c ≤ (1 - τ) * a + τ * b := by
      dsimp [c]
      nlinarith
    have hτc : τ * c = a / 2 := by
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      dsimp [τ]
      field_simp [hc_ne]
    have hhalf_pos : 0 < a / 2 := by positivity
    have hhalf_le : a / 2 ≤ (1 - τ) * a + τ * b := by
      nlinarith [hlower, hτc]
    exact lt_of_lt_of_le hhalf_pos hhalf_le
  refine ⟨z, ?_⟩
  -- The scaled affine interpolation now yields a strictly positive explicit payoff.
  rw [hz_scale, hz_combo]
  exact mul_pos hτ_pos hmix_pos

/-- Helper for Lemma 6.5: failure of the explicit variational inequality forces the displayed gap
value to be strictly positive. -/
lemma explicitGapFunction_pos_of_not_isSolution
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (hQconv : Convex ℝ Q) (B : E →ₗ[ℝ] E)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (w : Q)
    (hnot : ¬ ∀ v ∈ Q, 0 ≤ inner ℝ (B (w : E)) (v - (w : E))) :
    0 <
      sSup
        (Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((w : E) - (v : E))) := by
  rcases exists_positive_explicitPayoff_of_not_isSolution Q hQconv B w hnot with
    ⟨u, hu_pos⟩
  have hu_le :
      inner ℝ (B (u : E)) ((w : E) - (u : E)) ≤
        sSup (Set.range fun v : Q ↦ inner ℝ (B (v : E)) ((w : E) - (v : E))) := by
    -- Compare the positive feasible payoff with the defining supremum of the explicit gap.
    exact le_csSup (explicitGapFunction_range_bddAbove Q B hψmax w) ⟨u, rfl⟩
  exact lt_of_lt_of_le hu_pos hu_le

/-- Lemma 6.5, the linear specialization of (6.1.44)–(6.1.45).
As on page 441 the set is closed, bounded and convex. In finite dimension
compactness also guarantees attainment, so no oracle hypothesis is required. -/
theorem isSolution_iff_isMinOn_explicitGapFunction
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (hQconv : Convex ℝ Q) (hQ : IsCompact Q) (B : E →ₗ[ℝ] E)
    (hBmono : ∀ h : E, 0 ≤ inner ℝ (B h) h)
    (wStar : Q) :
    (∀ v ∈ Q, 0 ≤ inner ℝ (B (wStar : E)) (v - (wStar : E))) ↔
      IsMinOn
        (fun w : Q ↦
          sSup
            (Set.range fun v : Q ↦
              inner ℝ (B (v : E)) ((w : E) - (v : E))))
        Set.univ
        wStar := by
  let A := ((innerₗ E).comp B).toAffineMap
  let P := AffineVariationalInequalityProblem.mk Q hQ.isBounded hQ.isClosed hQconv A ⟨hBmono⟩
  have hi := P.isSolution_iff_isMinOn_gapFunction wStar
  exact (show (∀ v ∈ Q, 0 ≤ inner ℝ (B (wStar : E)) (v - (wStar : E))) ↔
    P.IsSolution wStar from ⟨fun h => ⟨wStar.property,h⟩,fun h => h.2⟩).trans hi

/-- Source-facing corollary to Lemma 6.5: under the textbook convexity hypothesis, any feasible
point satisfying the explicit variational inequality has explicit gap value `0` for the supremum
bridge `ψ(w) = sup_{v ∈ Q} ⟪B(v), w - v⟫`, with `hψmax` recording that the displayed supremum is a
genuine maximum. -/
theorem explicitGapFunction_eq_zero_of_isSolution
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (_hQconv : Convex ℝ Q) (B : E →ₗ[ℝ] E)
    (hBmono : ∀ h : E, 0 ≤ inner ℝ (B h) h)
    (hψmax :
      ∀ w : Q, ∃ v : Q,
        IsGreatest
          (Set.range fun u : Q ↦ inner ℝ (B (u : E)) ((w : E) - (u : E)))
          (inner ℝ (B (v : E)) ((w : E) - (v : E))))
    (wStar : Q)
    (hsol : ∀ v ∈ Q, 0 ≤ inner ℝ (B (wStar : E)) (v - (wStar : E))) :
    sSup
      (Set.range fun v : Q ↦
        inner ℝ (B (v : E)) ((wStar : E) - (v : E))) = 0 := by
  -- This is the source-facing zero-gap theorem proved directly on the explicit payoff surface.
  exact explicitGapFunction_eq_zero_of_isSolutionAux Q B hBmono hψmax wStar hsol

end
