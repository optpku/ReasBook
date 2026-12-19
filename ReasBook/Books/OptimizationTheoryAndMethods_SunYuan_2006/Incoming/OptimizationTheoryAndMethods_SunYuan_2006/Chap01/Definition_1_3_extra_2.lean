/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Geometry.Convex.Cone.Nonempty
import ReasLib.Geometry.Convex.Cone.PositiveHull
import ReasLib.Analysis.Convex.Orthant
import ReasLib.Analysis.InnerProductSpace.Halfspace

open scoped RealInnerProductSpace

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_3_extra_2.lean
Chapter01 Definition 1.3-extra-2 (1). A nonempty set is a cone if it is closed under
multiplication by positive scalars.
-/
#check (@_root_.Set.IsNonemptyCone :
  ∀ {E : Type v} (𝕜 : Type u) [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E], Set E → Prop)

#check (@_root_.Set.isNonemptyCone_iff :
  ∀ {𝕜 : Type u} {E : Type v} [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] {C : Set E},
    Set.IsNonemptyCone 𝕜 C ↔ C.Nonempty ∧
      (∀ ⦃a : 𝕜⦄, 0 < a → ∀ ⦃x : E⦄, x ∈ C → a • x ∈ C))

/- Chapter01 Definition 1.3-extra-2 (2). A nonempty convex cone is a nonempty set
that equals the carrier of its canonical convex cone hull. -/
#check (@_root_.Set.IsNonemptyConvexCone :
  ∀ (𝕜 : Type u) {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E],
    Set E → Prop)

#check (@_root_.Set.isNonemptyConvexCone_iff_nonempty_hull_eq :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C ↔
      C.Nonempty ∧ (ConvexCone.hull 𝕜 C : Set E) = C)

#check (@_root_.Set.isNonemptyConvexCone_iff :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C ↔
      Set.IsNonemptyCone 𝕜 C ∧ (∀ ⦃x y : E⦄, x ∈ C → y ∈ C → x + y ∈ C))

#check (@_root_.Set.IsNonemptyConvexCone.toConvexCone :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C → ConvexCone 𝕜 E)

#check (@_root_.ConvexCone.toIsNonemptyConvexCone :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : ConvexCone 𝕜 E}, Set.Nonempty (C : Set E) → Set.IsNonemptyConvexCone 𝕜 (C : Set E))

#check (@_root_.Set.IsNonemptyConvexCone.hull_eq :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C → (ConvexCone.hull 𝕜 C : Set E) = C)

#check (@_root_.Set.IsNonemptyConvexCone.mem_hull_iff :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C → ∀ {x : E}, x ∈ ConvexCone.hull 𝕜 C ↔ x ∈ C)

#check (@_root_.Set.IsNonemptyConvexCone.isNonemptyCone :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C → Set.IsNonemptyCone 𝕜 C)

#check (@_root_.Set.IsNonemptyConvexCone.add_mem :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C → ∀ {x y : E}, x ∈ C → y ∈ C → x + y ∈ C)

#check (@_root_.Set.IsNonemptyConvexCone.convex :
  ∀ {𝕜 : Type u} {E : Type v} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    {C : Set E}, Set.IsNonemptyConvexCone 𝕜 C → Convex 𝕜 C)

/- The positive hull consists of strictly positive scalar multiples of points in the set. -/
#check (@_root_.Set.positiveHull :
  ∀ {E : Type v} (𝕜 : Type u) [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E], Set E → Set E)

#check (@_root_.Set.mem_positiveHull_iff :
  ∀ {𝕜 : Type u} {E : Type v} [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] {S : Set E} {y : E},
    y ∈ Set.positiveHull 𝕜 S ↔ ∃ a : 𝕜, 0 < a ∧ ∃ x ∈ S, a • x = y)

#check (@_root_.Set.positiveHull_min :
  ∀ {𝕜 : Type u} {E : Type v} [Zero 𝕜] [LT 𝕜] [SMul 𝕜 E] {S C : Set E},
    S ⊆ C → Set.IsNonemptyCone 𝕜 C → Set.positiveHull 𝕜 S ⊆ C)

#check (@_root_.Set.positiveHull_eq_hull :
  ∀ {𝕜 : Type u} {E : Type v} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E},
    Convex 𝕜 S → Set.positiveHull 𝕜 S = (ConvexCone.hull 𝕜 S : Set E))

#check (@_root_.Set.subset_positiveHull :
  ∀ {𝕜 : Type u} {E : Type v} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E}, S ⊆ Set.positiveHull 𝕜 S)

#check (@_root_.Set.isNonemptyConvexCone_positiveHull :
  ∀ {𝕜 : Type u} {E : Type v} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E},
    S.Nonempty → Convex 𝕜 S → Set.IsNonemptyConvexCone 𝕜 (Set.positiveHull 𝕜 S))

/- Chapter01 Definition 1.3-extra-2 (4). The positive hull of a nonempty convex set
is the smallest convex cone containing it. -/
#check (@_root_.Set.positiveHull_isLeast :
  ∀ {𝕜 : Type u} {E : Type v} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E},
    S.Nonempty → Convex 𝕜 S →
      IsLeast {C : Set E | Set.IsNonemptyConvexCone 𝕜 C ∧ S ⊆ C} (Set.positiveHull 𝕜 S))

#check (@_root_.nonnegativeOrthant_eq_positive :
  ∀ {n : ℕ}, ({x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i} : Set (Fin n → ℝ)) =
    (ConvexCone.positive ℝ (Fin n → ℝ) : Set (Fin n → ℝ)))

/- Chapter01 Definition 1.3-extra-2 (5). The nonnegative orthant of ℝⁿ is a convex cone. -/
#check (@_root_.isNonemptyConvexCone_nonnegativeOrthant :
  ∀ {n : ℕ}, Set.IsNonemptyConvexCone ℝ ({x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i} : Set (Fin n → ℝ)))

/- Chapter01 Definition 1.3-extra-2 (6). The positive orthant of ℝⁿ is a convex cone. -/
#check (@_root_.isNonemptyConvexCone_positiveOrthant :
  ∀ {n : ℕ}, Set.IsNonemptyConvexCone ℝ ({x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} : Set (Fin n → ℝ)))

#check (@_root_.Set.innerNonposHalfspaceIntersection :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E], (ι → E) → Set E)

#check (@_root_.Set.mem_innerNonposHalfspaceIntersection_iff :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {b : ι → E} {x : E},
    x ∈ Set.innerNonposHalfspaceIntersection b ↔ ∀ i, ⟪x, b i⟫ ≤ (0 : ℝ))

/- Chapter01 Definition 1.3-extra-2 (7). An intersection of closed half-spaces
defined by nonpositive inner products is a convex cone, including for a finite family. -/
#check (@_root_.Set.isNonemptyConvexCone_innerNonposHalfspaceIntersection :
  ∀ {ι : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ι → E),
    Set.IsNonemptyConvexCone ℝ (Set.innerNonposHalfspaceIntersection b))
