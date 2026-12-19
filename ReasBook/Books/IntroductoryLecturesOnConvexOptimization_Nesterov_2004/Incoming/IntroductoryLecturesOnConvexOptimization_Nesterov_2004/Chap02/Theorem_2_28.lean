/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Compactness
import ReasLib.Geometry.Convex.Cone.Closed
open PointedCone (hull)
open scoped Pointwise

/-!
Theorem 2.28 lies in the convex-geometry and topological-closure domain for subsets of
finite-dimensional real normed spaces.

Sampled owner-style declarations:
* `PointedCone.hull` together with `PointedCone.convex`
* `IsClosed.add_left_of_isCompact` and `IsClosed.add_right_of_isCompact`
* `Convex.convexJoin`, `segment_eq_image_lineMap`, and
  `AffineMap.lineMap_continuous_uncurry`
* `Convex.affine_image`, `Convex.affine_preimage`, `IsClosed.preimage`,
  `Metric.isCompact_iff_isClosed_bounded`, and `IsCompact.image`

Best owner abstractions:
* `PointedCone ℝ E` for conic hulls
* `IsCompact Q` for the compact-source bridge items
* `Convex ℝ s` for convexity-preservation items
* `IsClosed s` and `IsCompact s` for the finite-dimensional closedness bridges
* affine maps `E₁ →ᵃ[ℝ] E₂` for the image/preimage items, with compactness supplying the
  closed-image bridge

Primitive data:
* finite-dimensional real normed spaces `E`, `E₁`
* real normed codomains `E₂`
* sets `Q₁`, `Q₂`
* an affine map `f`

Derived API:
* direct owner checks for the intersection, product, convex-join, and affine image/preimage
  closure rules
* the compact-source bridge theorem for item (8)
* the source-facing finite-dimensional bridge statements in items (4), (8), (10), and (12)

Source/core/bridge triage:
* direct owner checks: items (1), (2), (3), (5), (6), (7), (9), (11), (13), and (14)
* source-facing bridge items: (4), (10), and (12)
* bridge/view compact-source core: item (8) as `PointedCone.isClosed_hull_of_isCompact_of_zero_not_mem`
* derived source-facing corollary: the Euclidean-style closed-and-bounded form of item (8)

This file therefore reuses direct owner checks wherever the exact API already exists, keeps the
compact-source core visible where compactness is the real primitive input, and derives the
textbook closed-and-bounded corollaries from that core.
-/

/- Theorem 2.28 (1), (2), (3), and (9) are direct owner checks. -/
#check (@_root_.Convex.inter :
  ∀ {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {s t : Set E}, Convex 𝕜 s → Convex 𝕜 t → Convex 𝕜 (s ∩ t))
#check (@_root_.IsClosed.inter :
  ∀ {X : Type*} {s t : Set X} [TopologicalSpace X],
    IsClosed s → IsClosed t → IsClosed (s ∩ t))
#check (@_root_.Convex.add :
  ∀ {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {s t : Set E}, Convex 𝕜 s → Convex 𝕜 t → Convex 𝕜 (s + t))
#check (@_root_.Convex.convexJoin :
  ∀ {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {s t : Set E}, Convex 𝕜 s → Convex 𝕜 t → Convex 𝕜 (convexJoin 𝕜 s t))

section FiniteDimensionalReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q₁ Q₂ : Set E}

/-- Theorem 2.28 (1): source item (4). The Minkowski sum of two closed subsets of `ℝⁿ` is closed
if one summand is bounded. -/
-- Proof sketch: in finite dimensions, the closed bounded summand is compact, so apply
-- `IsClosed.add_left_of_isCompact` or `IsClosed.add_right_of_isCompact`.
theorem isClosed_add_of_isClosed_of_isBounded
    (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hbounded : Bornology.IsBounded Q₁ ∨ Bornology.IsBounded Q₂) :
    IsClosed (Q₁ + Q₂) := by
  rcases hbounded with hQ₁_bounded | hQ₂_bounded
  · simpa using hQ₂_closed.add_left_of_isCompact
      (Metric.isCompact_of_isClosed_isBounded hQ₁_closed hQ₁_bounded)
  · simpa using hQ₁_closed.add_right_of_isCompact
      (Metric.isCompact_of_isClosed_isBounded hQ₂_closed hQ₂_bounded)

end FiniteDimensionalReal

/- Theorem 2.28 (7) is the direct owner declaration `PointedCone.convex`
specialized to `hull ℝ Q₁`. -/
#check (@_root_.PointedCone.convex :
  ∀ {R E : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] [AddCommMonoid E]
    [Module R E] (C : PointedCone R E), Convex R (C : Set E))

#check (@_root_.PointedCone.mem_hull_of_convex_iff :
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] {Q₁ : Set E}, Convex ℝ Q₁ →
    ∀ {z : E}, z ∈ (hull ℝ Q₁ : Set E) ↔ z = 0 ∨ ∃ r : ℝ, 0 < r ∧ z ∈ r • Q₁)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_28.lean
Theorem 2.28 (8) uses closedness of the pointed hull of a compact convex set avoiding zero. -/
#check (@_root_.PointedCone.isClosed_hull_of_isCompact_of_zero_not_mem :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q₁ : Set E},
    IsCompact Q₁ → Convex ℝ Q₁ → (0 : E) ∉ Q₁ → IsClosed (hull ℝ Q₁ : Set E))

section FiniteDimensionalReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q₁ Q₂ : Set E}

/-- Theorem 2.28 (2): source item (8). The pointed cone hull of a closed bounded convex
subset of `ℝⁿ` that avoids the origin is closed. -/
-- Proof sketch: in finite dimensions, a closed bounded set is compact, so apply the compact-source
-- bridge theorem.
theorem isClosed_hull_of_isClosed_of_isBounded_of_zero_not_mem
    (hQ₁_closed : IsClosed Q₁) (hQ₁_bounded : Bornology.IsBounded Q₁)
    (hQ₁_convex : Convex ℝ Q₁) (hQ₁_zero : (0 : E) ∉ Q₁) :
    IsClosed ((hull ℝ Q₁ : PointedCone ℝ E) : Set E) :=
  PointedCone.isClosed_hull_of_isCompact_of_zero_not_mem
    (Metric.isCompact_of_isClosed_isBounded hQ₁_closed hQ₁_bounded) hQ₁_convex hQ₁_zero

omit [FiniteDimensional ℝ E] in
/-- Compact-source bridge for Theorem 2.28 (10): the convex join of two compact subsets of a real
normed space is compact. -/
theorem isCompact_convexJoin
    (hQ₁_compact : IsCompact Q₁) (hQ₂_compact : IsCompact Q₂) :
    IsCompact (convexJoin ℝ Q₁ Q₂) :=
  IsCompact.convexJoin hQ₁_compact hQ₂_compact

/-- Theorem 2.28 (3): source item (10). The convex join of two closed bounded subsets of `ℝⁿ` is
closed. -/
-- Proof sketch: realize `convexJoin ℝ Q₁ Q₂` as the image of
-- `Set.Icc (0 : ℝ) 1 ×ˢ Q₁ ×ˢ Q₂` under the continuous interpolation map
-- `(t, x, y) ↦ (1 - t) • x + t • y`, then use compactness of the domain.
theorem isClosed_convexJoin_of_isClosed_of_isBounded
    (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hQ₁_bounded : Bornology.IsBounded Q₁) (hQ₂_bounded : Bornology.IsBounded Q₂) :
    IsClosed (convexJoin ℝ Q₁ Q₂) :=
  (IsCompact.convexJoin
    (Metric.isCompact_of_isClosed_isBounded hQ₁_closed hQ₁_bounded)
    (Metric.isCompact_of_isClosed_isBounded hQ₂_closed hQ₂_bounded)).isClosed

end FiniteDimensionalReal

/- Theorem 2.28 (5) and (6) are direct owner checks. -/
#check (@_root_.Convex.prod :
  ∀ {𝕜 E F : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [AddCommMonoid F]
    [SMul 𝕜 E] [SMul 𝕜 F] {s : Set E} {t : Set F},
    Convex 𝕜 s → Convex 𝕜 t → Convex 𝕜 (s ×ˢ t))
#check (@_root_.IsClosed.prod :
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {t : Set Y},
    IsClosed s → IsClosed t → IsClosed (s ×ˢ t))

section Affine

variable {E₁ E₂ : Type*}
variable [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
variable [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

variable {Q₁ : Set E₁}
variable (f : E₁ →ᵃ[ℝ] E₂)

/- Theorem 2.28 (11), (13), and (14) are direct owner checks. For item (14), the textbook
boundedness assumption is auxiliary and does not affect the canonical closed-preimage statement.
For item (12), the local bridge keeps the valid compact-source closed-image consequence. -/
#check (@_root_.Convex.affine_image :
  ∀ {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] {s : Set E} (f : E →ᵃ[𝕜] F),
    Convex 𝕜 s → Convex 𝕜 (f '' s))
#check (@_root_.Convex.affine_preimage :
  ∀ {𝕜 E F : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] (f : E →ᵃ[𝕜] F) {s : Set F},
    Convex 𝕜 s → Convex 𝕜 (f ⁻¹' s))
#check (@_root_.IsClosed.preimage :
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y},
    Continuous f → ∀ {t : Set Y}, IsClosed t → IsClosed (f ⁻¹' t))

/-- Theorem 2.28 (4): source item (12). The affine image of a closed bounded subset of `ℝⁿ` is
closed in `ℝᵐ`. -/
-- Proof sketch: a closed bounded subset of a finite-dimensional real normed space is compact, and
-- the image of a compact set under a continuous affine map is compact, hence closed.
theorem isClosed_affine_image_of_isClosed_of_isBounded
    (hQ₁_closed : IsClosed Q₁) (hQ₁_bounded : Bornology.IsBounded Q₁) :
    IsClosed (f '' Q₁) := by
  simpa using
    (Metric.isCompact_of_isClosed_isBounded hQ₁_closed hQ₁_bounded).image
      f.continuous_of_finiteDimensional |>.isClosed

end Affine
