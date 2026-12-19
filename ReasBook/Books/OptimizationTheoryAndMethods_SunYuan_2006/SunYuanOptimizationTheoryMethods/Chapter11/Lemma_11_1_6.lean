/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_9
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_3_4
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_7_5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section

open Filter

section Chapter11Lemma1116

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- The source-facing layer here is the iterate-level convergence statement. The core reusable
-- owners are Chapter 1's `IsDescentDirectionAt` for descent directions and mathlib's canonical
-- angle owner `InnerProductGeometry.angle` for the angle between the search direction and the
-- negative gradient. The companion API
-- `IsDescentDirectionAt.direction_ne` / `IsDescentDirectionAt.gradient_ne` keeps the angle term
-- on its intended nondegenerate domain without duplicating separate public nonzero hypotheses.

/- Companion API for the source angle term: the descent-direction owner already keeps both
arguments of `InnerProductGeometry.angle` nonzero along the iterate sequence. -/
/-- The descent-direction hypothesis makes every search direction nonzero. -/
theorem searchDirection_ne_of_descent
    (f : Point → ℝ) (x d : ℕ → Point)
    (h_descent : ∀ k : ℕ, IsDescentDirectionAt f (x k) (d k)) :
    ∀ k : ℕ, d k ≠ 0 :=
  fun k ↦ (h_descent k).direction_ne

/-- The descent-direction hypothesis makes every iterate gradient nonzero. -/
theorem gradient_ne_of_descent
    (f : Point → ℝ) (x d : ℕ → Point)
    (h_descent : ∀ k : ℕ, IsDescentDirectionAt f (x k) (d k)) :
    ∀ k : ℕ, gradient f (x k) ≠ 0 :=
  fun k ↦ (h_descent k).gradient_ne

/-- Helper for Chapter11 Lemma 11.1.6: a nonincreasing objective keeps every iterate inside the
anchored lower level set `lowerLevelSetOn Set.univ f (x 0)`. -/
lemma iterate_mem_lowerLevelSetOn_univ
    (f : Point → ℝ) (x : ℕ → Point)
    (h_objectiveDecrease : ∀ k : ℕ, f (x (k + 1)) ≤ f (x k)) :
    ∀ k : ℕ, x k ∈ lowerLevelSetOn Set.univ f (x 0) := by
  intro k
  induction k with
  | zero =>
      -- The initial iterate belongs to its own anchored lower level set.
      exact self_mem_lowerLevelSetOn Set.univ f (by simp : x 0 ∈ Set.univ)
  | succ k ih =>
      -- Monotonic decrease propagates the lower-level-set membership to the next iterate.
      rw [mem_lowerLevelSetOn] at ih ⊢
      refine ⟨by simp, ?_⟩
      exact le_trans (h_objectiveDecrease k) ih.2

/-- Helper for Chapter11 Lemma 11.1.6: strong convexity makes the initial lower level set
`lowerLevelSetOn Set.univ f x0` compact and convex. -/
lemma initialLowerLevelSet_compact_convex
    (f : Point → ℝ) (x0 : Point) (m : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f) :
    IsCompact (lowerLevelSetOn Set.univ f x0) ∧
      Convex ℝ (lowerLevelSetOn Set.univ f x0) := by
  have hLowerUniv : HasHessianLowerBoundOn Set.univ f m := by
    -- Strong convexity is converted once into the domain-wide Hessian lower bound on `Set.univ`.
    exact
      (strongConvexOn_iff_iteratedFDeriv_lower_bound
        isOpen_univ convex_univ hC2.contDiffOn m).1 hStrong
  have hBounded :
      Bornology.IsBounded (lowerLevelSetOn Set.univ f x0) := by
    -- The Chapter 1 lower-level-set theorem supplies boundedness on the anchored level set.
    exact
      lowerLevelSetOn.bounded_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (S := Set.univ) (f := f) (x0 := x0) (hx0 := by simp) isOpen_univ convex_univ hC2.contDiffOn
        ⟨m, hm, hLowerUniv⟩
  have hClosed : IsClosed (lowerLevelSetOn Set.univ f x0) := by
    -- Continuity of `f` closes the same anchored lower level set inside the ambient Euclidean
    -- space.
    exact
      isClosed_lowerLevelSetOn_of_isClosed
        (S := Set.univ) (f := f) (x0 := x0) isClosed_univ hC2.continuous.continuousOn
  have hConvex :
      Convex ℝ (lowerLevelSetOn Set.univ f x0) := by
    -- The domain-wide Hessian lower bound also gives convexity of the anchored lower level set.
    exact
      lowerLevelSetOn.convex_lowerLevelSetOn_of_hasHessianLowerBoundOn
        (S := Set.univ) (f := f) (x0 := x0) (hx0 := by simp) isOpen_univ convex_univ
        hC2.contDiffOn ⟨m, hm, hLowerUniv⟩
  refine ⟨?_, hConvex⟩
  exact (Metric.isCompact_iff_isClosed_bounded).2 ⟨hClosed, hBounded⟩

/-- Helper for Chapter11 Lemma 11.1.6: a compact initial lower level set contains a global
minimizer of `f`. -/
lemma exists_globalMinimizer_of_initialLowerLevelCompact
    (f : Point → ℝ) (x0 : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hCompact : IsCompact (lowerLevelSetOn Set.univ f x0)) :
    ∃ xStar : Point, IsMinOn f Set.univ xStar := by
  let K := lowerLevelSetOn Set.univ f x0
  have hK_nonempty : K.Nonempty := by
    exact ⟨x0, self_mem_lowerLevelSetOn Set.univ f (by simp : x0 ∈ Set.univ)⟩
  have hCont : ContinuousOn f K := hC2.continuous.continuousOn
  obtain ⟨xStar, hxStar_mem, hMinK⟩ := hCompact.exists_isMinOn hK_nonempty hCont
  refine ⟨xStar, ?_⟩
  rw [isMinOn_univ_iff]
  intro y
  by_contra hy_lt
  have hy_lt' : f y < f xStar := lt_of_not_ge hy_lt
  have hxStar_le_x0 : f xStar ≤ f x0 := by
    exact (mem_lowerLevelSetOn Set.univ f x0 xStar).1 hxStar_mem |>.2
  have hy_mem : y ∈ K := by
    rw [mem_lowerLevelSetOn]
    exact ⟨by simp, le_trans (le_of_lt hy_lt') hxStar_le_x0⟩
  exact not_lt_of_ge (hMinK hy_mem) hy_lt'

/-- Helper for Chapter11 Lemma 11.1.6: at a global minimizer of a strongly convex `C²`
objective, the objective gap dominates the squared distance. -/
lemma strongConvex_gap_ge_half_mul_dist_sq
    (f : Point → ℝ) (m : ℝ) (xStar x : Point)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (hMin : IsMinOn f Set.univ xStar) :
    f xStar + (m / 2) * ‖x - xStar‖ ^ (2 : ℕ) ≤ f x := by
  have hConv : ConvexOn ℝ Set.univ f := (hStrong.strictConvexOn hm).convexOn
  have hDiffStar : DifferentiableAt ℝ f xStar := by
    -- The minimizer is a genuine differentiability point because the objective is `C²`.
    exact
      ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xStar).differentiableAt
        (by norm_num)
  have hGradZero : gradient f xStar = 0 := by
    exact
      (isMinOn_univ_iff_gradient_eq_zero_of_convex f xStar hConv hDiffStar).1 hMin
  -- Route correction: keep the main estimate at the stable first-order support interface rather
  -- than expanding strong convexity directly at the target point.
  have hSupport :=
    strongConvexOnUniv_supportQuadratic_le (x := xStar) (y := x) f m hStrong hDiffStar
  simpa [hGradZero, norm_sub_rev] using hSupport

/-- Helper for Chapter11 Lemma 11.1.6: `C²` regularity on `Set.univ` makes the gradient field
`C¹` on `Set.univ`. -/
private lemma gradient_contDiffOnUniv
    (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f) :
    ContDiffOn ℝ 1 (gradient f) Set.univ := by
  have hC1fderiv : ContDiffOn ℝ 1 (fderiv ℝ f) Set.univ := by
    -- Differentiate the `C²` objective once before translating back through the Riesz isometry.
    simpa using hC2.contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)
  change ContDiffOn ℝ 1 (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z)) Set.univ
  exact (InnerProductSpace.toDual ℝ Point).symm.contDiff.comp_contDiffOn hC1fderiv

/-- Helper for Chapter11 Lemma 11.1.6: the Fréchet derivative of the gradient is continuous on
`Set.univ`. -/
private lemma fderivGradient_continuousOnUniv
    (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f) :
    ContinuousOn (fun z ↦ fderiv ℝ (gradient f) z) Set.univ := by
  -- Once `gradient f` is `C¹`, its derivative is continuous on the whole ambient space.
  exact
    (gradient_contDiffOnUniv f hC2).continuousOn_fderiv_of_isOpen
      isOpen_univ le_rfl

/-- Helper for Chapter11 Lemma 11.1.6: strong convexity bounds each realized one-step objective
drop by the current squared gradient norm times `cos² θ_k`. -/
lemma stepDrop_le_gradientNormSq_mul_cosSq
    (f : Point → ℝ) (m : ℝ) (x d : ℕ → Point) (α : ℕ → ℝ)
    (hStrong : StrongConvexOn Set.univ m f)
    (hm : 0 < m)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_alpha_pos : ∀ k : ℕ, 0 < α k)
    (h_descent : ∀ k : ℕ, IsDescentDirectionAt f (x k) (d k))
    (k : ℕ) :
    f (x k) - f (x (k + 1)) ≤
      (1 / (2 * m)) * ‖gradient f (x k)‖ ^ (2 : ℕ) *
        (Real.cos (InnerProductGeometry.angle (d k) (-gradient f (x k)))) ^ (2 : ℕ) := by
  let xk := x k
  let xkp1 := x (k + 1)
  have hDiffk : DifferentiableAt ℝ f xk := (h_descent k).differentiableAt
  have hdisp : xkp1 - xk = α k • d k := by
    exact sub_eq_iff_eq_add'.2 (by simpa [xk, xkp1, add_comm] using h_update k)
  -- The strong-convex support inequality at `xk` exposes the one-step drop.
  have hSupport :
      f xk + inner ℝ (gradient f xk) (xkp1 - xk) +
          (m / 2) * ‖xk - xkp1‖ ^ (2 : ℕ) ≤
        f xkp1 := by
    simpa [xk, xkp1] using
      strongConvexOnUniv_supportQuadratic_le (x := xk) (y := xkp1) f m hStrong hDiffk
  have hDrop :
      f xk - f xkp1 ≤
        -(α k * inner ℝ (gradient f xk) (d k)) -
          (m / 2) * (α k * ‖d k‖) ^ (2 : ℕ) := by
    -- Rewrite the support inequality through the realized step `xkp1 - xk = α_k d_k`.
    have hSupport' :
        f xk + inner ℝ (gradient f xk) (α k • d k) +
            (m / 2) * ‖α k • d k‖ ^ (2 : ℕ) ≤
          f xkp1 := by
      have hnorm :
          ‖xk - xkp1‖ ^ (2 : ℕ) = ‖α k • d k‖ ^ (2 : ℕ) := by
        have hneg : xk - xkp1 = -(α k • d k) := by
          rw [← hdisp]
          abel
        rw [hneg, norm_neg]
      have hSupport'' := hSupport
      rw [hdisp, hnorm] at hSupport''
      exact hSupport''
    have hNormSmul :
        ‖α k • d k‖ ^ (2 : ℕ) = (α k * ‖d k‖) ^ (2 : ℕ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h_alpha_pos k).le]
    rw [inner_smul_right, hNormSmul] at hSupport'
    linarith
  have hd_ne : d k ≠ 0 := searchDirection_ne_of_descent f x d h_descent k
  have hd_norm_pos : 0 < ‖d k‖ := norm_pos_iff.mpr hd_ne
  have hYoung :
      (-(inner ℝ (gradient f xk) (d k)) / ‖d k‖) * (α k * ‖d k‖) -
          (m / 2) * (α k * ‖d k‖) ^ (2 : ℕ) ≤
        (1 / (2 * m)) * (-(inner ℝ (gradient f xk) (d k)) / ‖d k‖) ^ (2 : ℕ) := by
    -- Complete the square in the scalar steplength variable once and keep the rest of the proof
    -- at the stable gradient-angle interface.
    exact
      youngMulSubHalfMulSq_le_halfInvMulSq
        (a := -(inner ℝ (gradient f xk) (d k)) / ‖d k‖)
        (t := α k * ‖d k‖) hm
  have hNormalize :
      -(α k * inner ℝ (gradient f xk) (d k)) =
        (-(inner ℝ (gradient f xk) (d k)) / ‖d k‖) * (α k * ‖d k‖) := by
    field_simp [hd_norm_pos.ne']
  have hCosSq :
      (-(inner ℝ (gradient f xk) (d k)) / ‖d k‖) ^ (2 : ℕ) =
        ‖gradient f xk‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (d k) (-gradient f xk))) ^ (2 : ℕ) := by
    have hCos :
        ‖gradient f xk‖ *
            Real.cos (InnerProductGeometry.angle (d k) (-gradient f xk)) =
          -(inner ℝ (gradient f xk) (d k)) / ‖d k‖ := by
      simpa [xk, neg_div] using
        gradientNorm_mul_cos_angle_searchDirection_negGradient_eq_neg_gradientInner_div_norm
          f xk (d k)
    have hCosPow := congrArg (fun t : ℝ ↦ t ^ (2 : ℕ)) hCos
    symm at hCosPow
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hCosPow
  calc
    f xk - f xkp1 ≤
        (-(inner ℝ (gradient f xk) (d k)) / ‖d k‖) * (α k * ‖d k‖) -
          (m / 2) * (α k * ‖d k‖) ^ (2 : ℕ) := by
          rw [hNormalize] at hDrop
          exact hDrop
    _ ≤ (1 / (2 * m)) * (-(inner ℝ (gradient f xk) (d k)) / ‖d k‖) ^ (2 : ℕ) :=
        hYoung
    _ =
        (1 / (2 * m)) * ‖gradient f (x k)‖ ^ (2 : ℕ) *
          (Real.cos (InnerProductGeometry.angle (d k) (-gradient f (x k)))) ^ (2 : ℕ) := by
          rw [hCosSq]
          ring

/-- Helper for Chapter11 Lemma 11.1.6: if a nonnegative summable tail satisfies
`a (N + k) < 1`, then the corresponding tail products stay uniformly bounded below by a
positive constant. -/
lemma tailProduct_lowerBound_of_summable_nonneg
    (a : ℕ → ℝ) (N : ℕ)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (ha_sum : Summable a)
    (h_tail_lt_one : ∀ k : ℕ, a (N + k) < 1) :
    ∃ p : ℝ, 0 < p ∧ ∀ n : ℕ, p ≤ Finset.prod (Finset.range n) (fun i ↦ 1 - a (N + i)) := by
  let b : ℕ → ℝ := fun k ↦ 1 - a (N + k)
  have ha_tail_sum : Summable (fun k : ℕ ↦ a (N + k)) := by
    -- Summability is stable under the tail shift `k ↦ N + k`.
    exact ha_sum.comp_injective (fun i j hij ↦ Nat.add_left_cancel hij)
  have hb_nonneg : ∀ k : ℕ, 0 ≤ b k := by
    -- Each tail factor lies in `[0, 1]` because `0 ≤ a (N + k) < 1`.
    intro k
    dsimp [b]
    linarith [ha_nonneg (N + k), h_tail_lt_one k]
  have hb_le_one : ∀ k : ℕ, b k ≤ 1 := by
    -- The same tail factors are bounded above by `1`.
    intro k
    dsimp [b]
    linarith [ha_nonneg (N + k)]
  have hb_pos : ∀ k : ℕ, 0 < b k := by
    -- Strict positivity keeps the infinite product away from zero.
    intro k
    dsimp [b]
    linarith [h_tail_lt_one k]
  have hneg_sum : Summable (fun k : ℕ ↦ -a (N + k)) := ha_tail_sum.neg
  have hb_mul : Multipliable b := by
    -- The tail factors are written in the canonical `1 + (-a)` form for the product API.
    simpa [b, sub_eq_add_neg] using Real.multipliable_one_add_of_summable hneg_sum
  have hp_pos : 0 < ∏' k : ℕ, b k := by
    -- The logarithmic product formula gives strict positivity of the full tail product.
    rw [← Real.rexp_tsum_eq_tprod hb_pos]
    · exact Real.exp_pos _
    · simpa [b, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hneg_sum
  refine ⟨∏' k : ℕ, b k, hp_pos, ?_⟩
  intro n
  have ha_tail_shift_sum : Summable (fun k : ℕ ↦ a ((N + n) + k)) := by
    -- Tail summability is stable under every further finite shift.
    exact ha_sum.comp_injective (fun i j hij ↦ Nat.add_left_cancel hij)
  have hneg_shift_sum : Summable (fun k : ℕ ↦ -a ((N + n) + k)) := ha_tail_shift_sum.neg
  have hb_mul_tail : Multipliable (fun k : ℕ ↦ b (k + n)) := by
    -- Rewrite the shifted factors once into the canonical `1 + (-a)` form.
    simpa [b, sub_eq_add_neg, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      Real.multipliable_one_add_of_summable hneg_shift_sum
  have htail_le_one : ∏' k : ℕ, b (k + n) ≤ 1 := by
    -- Every shifted tail product is at most `1` because all of its finite factors lie in `[0,1]`.
    refine hb_mul_tail.tprod_le_of_prod_range_le ?_
    intro m
    exact
      Finset.prod_le_one
        (fun i hi ↦ hb_nonneg (i + n))
        (fun i hi ↦ hb_le_one (i + n))
  have hprefix_nonneg :
      0 ≤ Finset.prod (Finset.range n) (fun i ↦ b i) := by
    -- Finite products of the nonnegative tail factors stay nonnegative.
    exact Finset.prod_nonneg (fun i hi ↦ hb_nonneg i)
  have hfactor :
      (Finset.prod (Finset.range n) (fun i ↦ b i)) * ∏' k : ℕ, b (k + n) = ∏' k : ℕ, b k := by
    -- Factor the full product into the first `n` terms and the shifted tail.
    have hfull_hasProd :
        HasProd b
          ((Finset.prod (Finset.range n) (fun i ↦ b i)) * ∏' k : ℕ, b (k + n)) := by
      exact hb_mul_tail.hasProd.prod_range_mul
    exact hfull_hasProd.tprod_eq.symm
  calc
    ∏' k : ℕ, b k
        = (Finset.prod (Finset.range n) (fun i ↦ b i)) * ∏' k : ℕ, b (k + n) := by
            rw [hfactor]
    _ ≤ Finset.prod (Finset.range n) (fun i ↦ b i) := by
      exact mul_le_of_le_one_right hprefix_nonneg htail_le_one
    _ = Finset.prod (Finset.range n) (fun i ↦ 1 - a (N + i)) := by
      simp [b]

/-- Chapter11 Lemma 11.1.6: for an unconstrained optimization problem on `ℝ^n`, let
`f : Point → ℝ` be twice continuously differentiable and uniformly, equivalently strongly,
convex on `ℝ^n` with modulus `m > 0`. Let `x`, `d`, and `α` be the iterates, search
directions, and positive line-search step sizes of a method satisfying
`x (k + 1) = x k + α k • d k` whose accepted line-search steps do not increase the objective,
`f (x (k + 1)) ≤ f (x k)`. Assume every `d k` is a descent direction at `x k`, formalized by
the Chapter 1 owner `IsDescentDirectionAt f (x k) (d k)`. The companion lemmas
`searchDirection_ne_of_descent` and `gradient_ne_of_descent` record that this keeps both vectors
in the source angle formula nonzero. The explicit decrease premise is the source-faithful
iterate-level content needed to keep the whole run in the initial lower level set used in the
proof through `(11.1.25)` to `(11.1.30)`. If

`∑' k, (Real.cos (InnerProductGeometry.angle (d k) (-gradient f (x k))))^2`

is finite, i.e. `∑_{k=1}^∞ cos^2 θ_k < ∞` in the source notation up to the harmless finite
initial-index convention difference between the source and Lean's `ℕ` indexing, then
`liminf ‖gradient f (x_k)‖ > 0`. -/
theorem liminf_gradientNorm_pos_of_summable_cos_angle_sq_of_strongConvex
    (f : Point → ℝ) (m : ℝ) (x d : ℕ → Point) (α : ℕ → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hm : 0 < m)
    (hStrong : StrongConvexOn Set.univ m f)
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_alpha_pos : ∀ k : ℕ, 0 < α k)
    (h_objectiveDecrease : ∀ k : ℕ, f (x (k + 1)) ≤ f (x k))
    (h_descent : ∀ k : ℕ, IsDescentDirectionAt f (x k) (d k))
    (h_summable :
      Summable
        (fun k : ℕ ↦
          (Real.cos (InnerProductGeometry.angle (d k) (-gradient f (x k)))) ^ (2 : ℕ))) :
    0 < liminf (fun k : ℕ ↦ ‖gradient f (x k)‖) atTop := by
  by_contra h_not
  let K : Set Point := lowerLevelSetOn Set.univ f (x 0)
  have hKCompactConvex := initialLowerLevelSet_compact_convex f (x 0) m hC2 hm hStrong
  have hKCompact : IsCompact K := by
    simpa [K] using hKCompactConvex.1
  have hKConvex : Convex ℝ K := by
    simpa [K] using hKCompactConvex.2
  obtain ⟨xStar, hMin⟩ := exists_globalMinimizer_of_initialLowerLevelCompact f (x 0) hC2 hKCompact
  let g : ℕ → ℝ := fun k ↦ f (x k) - f xStar
  let cosSq : ℕ → ℝ := fun k ↦
    (Real.cos (InnerProductGeometry.angle (d k) (-gradient f (x k)))) ^ (2 : ℕ)
  -- Keep the source-controlled lower-level-set geometry explicit.
  have hx_mem : ∀ k : ℕ, x k ∈ K := by
    simpa [K] using iterate_mem_lowerLevelSetOn_univ f x h_objectiveDecrease
  have hxStar_mem : xStar ∈ K := by
    dsimp [K]
    exact ⟨by simp, hMin (by simp : x 0 ∈ Set.univ)⟩
  have hDiffAt : ∀ k : ℕ, DifferentiableAt ℝ f (x k) := by
    intro k
    exact
      ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f (x k)).differentiableAt
        (by norm_num)
  have hConv : ConvexOn ℝ Set.univ f := (hStrong.strictConvexOn hm).convexOn
  have hDiffStar : DifferentiableAt ℝ f xStar := by
    exact
      ((hC2.of_le (by norm_num)).contDiffAt : ContDiffAt ℝ 1 f xStar).differentiableAt
        (by norm_num)
  have hGradZeroStar : gradient f xStar = 0 := by
    exact
      (isMinOn_univ_iff_gradient_eq_zero_of_convex f xStar hConv hDiffStar).1 hMin
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    dsimp [g]
    exact sub_nonneg.mpr (hMin (by simp : x k ∈ Set.univ))
  have hgap_step : ∀ k : ℕ, g (k + 1) ≤ g k := by
    intro k
    dsimp [g]
    linarith [h_objectiveDecrease k]
  have hgap_antitone : Antitone g := by
    intro i j hij
    induction hij with
    | refl =>
        exact le_rfl
    | @step j hij ih =>
        exact le_trans (hgap_step j) ih
  have hgap_grad : ∀ k : ℕ, g k ≤ (1 / m) * ‖gradient f (x k)‖ ^ (2 : ℕ) := by
    intro k
    simpa [g] using
      sub_globalMin_le_inv_mul_norm_gradient_sq_of_strongConvex
        f m (x k) xStar hm hStrong (hDiffAt k) hMin
  -- Next bound the gradient field on the compact initial lower level set.
  have hGradDiffOn : ∀ z ∈ K, DifferentiableAt ℝ (gradient f) z := by
    intro z hz
    have hC1z : ContDiffAt ℝ 1 (gradient f) z := by
      exact (gradient_contDiffOnUniv f hC2).contDiffAt (isOpen_univ.mem_nhds (by simp))
    exact hC1z.differentiableAt (by norm_num)
  have hDerivNormCont :
      ContinuousOn (fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) K := by
    exact ((fderivGradient_continuousOnUniv f hC2).norm).mono (by intro z hz; simp)
  have hDerivImageCompact :
      IsCompact ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' K) := by
    exact hKCompact.image_of_continuousOn hDerivNormCont
  have hDerivImageNonempty :
      ((fun z : Point ↦ ‖fderiv ℝ (gradient f) z‖) '' K).Nonempty := by
    exact ⟨‖fderiv ℝ (gradient f) (x 0)‖, ⟨x 0, hx_mem 0, rfl⟩⟩
  obtain ⟨M1, hM1Greatest⟩ := hDerivImageCompact.exists_isGreatest hDerivImageNonempty
  have hM1_bound : ∀ z ∈ K, ‖fderiv ℝ (gradient f) z‖ ≤ M1 := by
    intro z hz
    exact hM1Greatest.2 ⟨z, hz, rfl⟩
  have hM1_nonneg : 0 ≤ M1 := by
    rcases hM1Greatest.1 with ⟨z, hz, rfl⟩
    exact norm_nonneg _
  have hgrad_le_dist : ∀ k : ℕ, ‖gradient f (x k)‖ ≤ M1 * ‖x k - xStar‖ := by
    intro k
    have hLip :
        ‖gradient f (x k) - gradient f xStar‖ ≤ M1 * ‖x k - xStar‖ := by
      simpa using
        hKConvex.norm_image_sub_le_of_norm_fderiv_le
          (f := gradient f) hGradDiffOn hM1_bound hxStar_mem (hx_mem k)
    simpa [hGradZeroStar] using hLip
  have hGradNormCont : ContinuousOn (fun z : Point ↦ ‖gradient f z‖) K := by
    exact ((gradient_contDiffOnUniv f hC2).continuousOn.norm).mono (by intro z hz; simp)
  have hGradImageCompact :
      IsCompact ((fun z : Point ↦ ‖gradient f z‖) '' K) := by
    exact hKCompact.image_of_continuousOn hGradNormCont
  have hGradImageNonempty :
      ((fun z : Point ↦ ‖gradient f z‖) '' K).Nonempty := by
    exact ⟨‖gradient f (x 0)‖, ⟨x 0, hx_mem 0, rfl⟩⟩
  obtain ⟨G, hGGreatest⟩ := hGradImageCompact.exists_isGreatest hGradImageNonempty
  have hgrad_norm_le_G : ∀ k : ℕ, ‖gradient f (x k)‖ ≤ G := by
    intro k
    exact hGGreatest.2 ⟨x k, hx_mem k, rfl⟩
  -- Route correction: now that the gradient norms are uniformly bounded on the compact level set,
  -- the negated liminf hypothesis yields a genuinely small subsequence and hence `g k → 0`.
  have hgap_tendsto_zero : Tendsto g atTop (nhds 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    have hsqrt_pos : 0 < Real.sqrt (m * ε) := by
      apply Real.sqrt_pos.2
      positivity
    have hgrad_freq :
        ∃ᶠ k : ℕ in atTop, ‖gradient f (x k)‖ < Real.sqrt (m * ε) := by
      simpa using
        (Filter.frequently_lt_of_liminf_lt
          (u := fun k : ℕ ↦ ‖gradient f (x k)‖)
          (b := Real.sqrt (m * ε))
          (hu := Filter.isCoboundedUnder_ge_of_le atTop
            (f := fun k : ℕ ↦ ‖gradient f (x k)‖) (x := G) hgrad_norm_le_G)
          (h := lt_of_le_of_lt (not_lt.mp h_not) hsqrt_pos))
    have hgap_freq : ∃ᶠ k : ℕ in atTop, g k < ε := by
      refine hgrad_freq.mono ?_
      intro k hk
      have hmε_nonneg : 0 ≤ m * ε := by positivity
      have hgrad_sq_lt : ‖gradient f (x k)‖ ^ (2 : ℕ) < m * ε := by
        have hk_nonneg : 0 ≤ ‖gradient f (x k)‖ := norm_nonneg _
        have hsq_lt : ‖gradient f (x k)‖ ^ (2 : ℕ) < (Real.sqrt (m * ε)) ^ (2 : ℕ) := by
          nlinarith [hk, hk_nonneg, Real.sqrt_nonneg (m * ε)]
        simpa [Real.sq_sqrt hmε_nonneg] using hsq_lt
      have hgap_bound := hgap_grad k
      have hrhs_lt : (1 / m) * ‖gradient f (x k)‖ ^ (2 : ℕ) < ε := by
        have hscaled :=
          mul_lt_mul_of_pos_left hgrad_sq_lt (by positivity : 0 < 1 / m)
        simpa [hm.ne', div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
      exact lt_of_le_of_lt hgap_bound hrhs_lt
    have hgap_freq' : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ g k < ε := by
      simpa [Filter.frequently_atTop] using hgap_freq
    obtain ⟨k0, -, hk0_lt⟩ := hgap_freq' 0
    refine Filter.eventually_atTop.2 ⟨k0, ?_⟩
    intro k hk0_le
    have hk_lt : g k < ε := lt_of_le_of_lt (hgap_antitone hk0_le) hk0_lt
    have hnorm_lt : ‖g k‖ < ε := by
      simpa [Real.norm_of_nonneg (hg_nonneg k)] using hk_lt
    simpa [dist_eq_norm] using hnorm_lt
  have hgrad_sq_gap : ∀ k : ℕ, ‖gradient f (x k)‖ ^ (2 : ℕ) ≤ (2 * M1 ^ (2 : ℕ) / m) * g k := by
    intro k
    have hLip := hgrad_le_dist k
    have hGapDist :
        f xStar + (m / 2) * ‖x k - xStar‖ ^ (2 : ℕ) ≤ f (x k) := by
      simpa using strongConvex_gap_ge_half_mul_dist_sq f m xStar (x k) hC2 hm hStrong hMin
    have hGapDist' : (m / 2) * ‖x k - xStar‖ ^ (2 : ℕ) ≤ g k := by
      dsimp [g]
      linarith
    have hLipSq : ‖gradient f (x k)‖ ^ (2 : ℕ) ≤ M1 ^ (2 : ℕ) * ‖x k - xStar‖ ^ (2 : ℕ) := by
      have hsq :
          ‖gradient f (x k)‖ ^ (2 : ℕ) ≤ (M1 * ‖x k - xStar‖) ^ (2 : ℕ) := by
        nlinarith [hLip, norm_nonneg (gradient f (x k))]
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hsq
    have hDistSq :
        ‖x k - xStar‖ ^ (2 : ℕ) ≤ (2 / m) * g k := by
      have hscaledGap :=
        mul_le_mul_of_nonneg_left hGapDist' (by positivity : 0 ≤ 2 / m)
      simpa [div_eq_mul_inv, hm.ne', mul_assoc, mul_left_comm, mul_comm] using hscaledGap
    have hMul :
        M1 ^ (2 : ℕ) * ‖x k - xStar‖ ^ (2 : ℕ) ≤ M1 ^ (2 : ℕ) * ((2 / m) * g k) := by
      exact mul_le_mul_of_nonneg_left hDistSq (sq_nonneg M1)
    calc
      ‖gradient f (x k)‖ ^ (2 : ℕ) ≤ M1 ^ (2 : ℕ) * ((2 / m) * g k) := le_trans hLipSq hMul
      _ = (2 * M1 ^ (2 : ℕ) / m) * g k := by ring
  let C : ℝ := M1 ^ (2 : ℕ) / m ^ (2 : ℕ)
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hcosSq_nonneg : ∀ k : ℕ, 0 ≤ cosSq k := by
    intro k
    dsimp [cosSq]
    positivity
  -- The one-step descent estimate closes to the multiplicative recurrence from the source proof.
  have hgap_rec : ∀ k : ℕ, g (k + 1) ≥ (1 - C * cosSq k) * g k := by
    intro k
    have hdrop :=
      stepDrop_le_gradientNormSq_mul_cosSq
        f m x d α hStrong hm h_update h_alpha_pos h_descent k
    have hbase :
        (1 / (2 * m)) * ‖gradient f (x k)‖ ^ (2 : ℕ) ≤ C * g k := by
      have hscaled :=
        mul_le_mul_of_nonneg_left (hgrad_sq_gap k) (by positivity : 0 ≤ 1 / (2 * m))
      calc
        (1 / (2 * m)) * ‖gradient f (x k)‖ ^ (2 : ℕ)
            ≤ (1 / (2 * m)) * ((2 * M1 ^ (2 : ℕ) / m) * g k) := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
        _ = C * g k := by
          dsimp [C]
          field_simp [hm.ne']
    have hscaled :
        (1 / (2 * m)) * ‖gradient f (x k)‖ ^ (2 : ℕ) * cosSq k ≤ C * g k * cosSq k := by
      exact mul_le_mul_of_nonneg_right hbase (hcosSq_nonneg k)
    have hdrop' : g k - g (k + 1) ≤ C * g k * cosSq k := by
      calc
        g k - g (k + 1) = f (x k) - f (x (k + 1)) := by
          dsimp [g]
          ring
        _ ≤ (1 / (2 * m)) * ‖gradient f (x k)‖ ^ (2 : ℕ) * cosSq k := by
          simpa [cosSq] using hdrop
        _ ≤ C * g k * cosSq k := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hscaled
    nlinarith [hdrop', hg_nonneg k]
  have hCseq_nonneg : ∀ k : ℕ, 0 ≤ C * cosSq k := by
    intro k
    positivity
  have hCseq_sum : Summable (fun k : ℕ ↦ C * cosSq k) := by
    simpa [cosSq] using h_summable.mul_left C
  have hCseq_eventually_lt_one : ∀ᶠ k : ℕ in atTop, C * cosSq k < 1 := by
    have hCseq_tendsto_zero : Tendsto (fun k : ℕ ↦ C * cosSq k) atTop (nhds 0) :=
      hCseq_sum.tendsto_atTop_zero
    exact (tendsto_order.1 hCseq_tendsto_zero).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hCseq_eventually_lt_one
  have hTailLtOne : ∀ k : ℕ, C * cosSq (N + k) < 1 := by
    intro k
    exact hN (N + k) (Nat.le_add_right N k)
  obtain ⟨p, hp_pos, hp_le⟩ :=
    tailProduct_lowerBound_of_summable_nonneg
      (a := fun k : ℕ ↦ C * cosSq k) (N := N) hCseq_nonneg hCseq_sum hTailLtOne
  have hgN_pos : 0 < g N := by
    by_contra hgN_not_pos
    have hgN_eq_zero : g N = 0 := by
      linarith [hg_nonneg N]
    have hGapN :
        f xStar + (m / 2) * ‖x N - xStar‖ ^ (2 : ℕ) ≤ f (x N) := by
      simpa using strongConvex_gap_ge_half_mul_dist_sq f m xStar (x N) hC2 hm hStrong hMin
    have hsq_zero : ‖x N - xStar‖ ^ (2 : ℕ) = 0 := by
      have hGapN' : (m / 2) * ‖x N - xStar‖ ^ (2 : ℕ) ≤ 0 := by
        dsimp [g] at hgN_eq_zero
        linarith [hGapN, hgN_eq_zero]
      have hsq_le_zero : ‖x N - xStar‖ ^ (2 : ℕ) ≤ 0 := by
        nlinarith [hGapN', hm]
      exact le_antisymm hsq_le_zero (by positivity)
    have hnorm_zero : ‖x N - xStar‖ = 0 := by
      nlinarith [hsq_zero]
    have hxN_eq : x N = xStar := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    have hGradZeroN : gradient f (x N) = 0 := by
      simpa [hxN_eq] using hGradZeroStar
    exact (gradient_ne_of_descent f x d h_descent N) hGradZeroN
  -- The positive tail product forces a uniform positive lower bound for the objective gap.
  have hpartial_lower :
      ∀ n : ℕ,
        (Finset.prod (Finset.range n) (fun i ↦ 1 - C * cosSq (N + i))) * g N ≤ g (N + n) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hfactor_nonneg : 0 ≤ 1 - C * cosSq (N + n) := by
          linarith [hTailLtOne n, hCseq_nonneg (N + n)]
        have hstep := hgap_rec (N + n)
        calc
          (Finset.prod (Finset.range (n + 1)) (fun i ↦ 1 - C * cosSq (N + i))) * g N
              = (1 - C * cosSq (N + n)) *
                  ((Finset.prod (Finset.range n) (fun i ↦ 1 - C * cosSq (N + i))) * g N) := by
                    rw [Finset.prod_range_succ]
                    ring
          _ ≤ (1 - C * cosSq (N + n)) * g (N + n) := by
            exact mul_le_mul_of_nonneg_left ih hfactor_nonneg
          _ ≤ g (N + (n + 1)) := by
            simpa [Nat.add_assoc, mul_assoc, mul_left_comm, mul_comm] using hstep
  have htail_gap : ∀ n : ℕ, p * g N ≤ g (N + n) := by
    intro n
    exact le_trans (mul_le_mul_of_nonneg_right (hp_le n) (hg_nonneg N)) (hpartial_lower n)
  have hp_gap_pos : 0 < p * g N := mul_pos hp_pos hgN_pos
  have hEventuallySmall : ∀ᶠ k : ℕ in atTop, g k < p * g N := by
    exact (tendsto_order.1 hgap_tendsto_zero).2 _ hp_gap_pos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hEventuallySmall
  have hUpper : g (N + M) < p * g N := by
    exact hM (N + M) (Nat.le_add_left M N)
  exact not_lt_of_ge (htail_gap M) hUpper

end Chapter11Lemma1116
