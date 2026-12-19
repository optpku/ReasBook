/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2

section Chapter01Definition13Extra1

variable {n : ℕ}

open scoped BigOperators

-- Domain sampling for this file:
-- * `convexHull` is the canonical mathlib owner for convex hulls of subsets of a real vector space.
-- * `convexHull_eq_iInter` is the canonical lattice-style description as the intersection of all
--   convex supersets.
-- * `convexHull_eq` is the canonical finite-convex-combination description.
-- * `subset_convexHull` and `convexHull_min` express the minimality statement.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_3_extra_1.lean
Chapter01 Definition 1.3-extra-1

For `S : Set (EuclideanSpace ℝ (Fin n))`, the convex hull of `S` is
`convexHull ℝ S`. The main check refers directly to Mathlib's convex hull operation.
The source assumes `S` is nonempty, but that hypothesis is redundant for the owner itself, which
is defined for arbitrary sets and specializes directly to the textbook setting.

Primitive data: only the set `S`.

Derived API already available in mathlib:
- `convexHull_eq_iInter`: `convexHull ℝ S` is the intersection of all convex sets containing `S`.
- `convexHull_eq`: `convexHull ℝ S` is the set of finite convex combinations of points of `S`.

The statement that `convexHull ℝ S` is the smallest convex set containing `S` is expressed by
`subset_convexHull` and `convexHull_min`.
-/
#check (_root_.convexHull ℝ : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)))

#check (_root_.convexHull_eq_iInter ℝ :
  ∀ S : Set (EuclideanSpace ℝ (Fin n)),
    convexHull ℝ S = ⋂ (T : Set (EuclideanSpace ℝ (Fin n))) (_ : S ⊆ T) (_ : Convex ℝ T), T)

#check (_root_.convexHull_eq :
  ∀ S : Set (EuclideanSpace ℝ (Fin n)),
    convexHull ℝ S =
      { x : EuclideanSpace ℝ (Fin n) |
        ∃ (ι : Type) (t : Finset ι) (w : ι → ℝ) (z : ι → EuclideanSpace ℝ (Fin n)),
          (∀ i ∈ t, 0 ≤ w i) ∧
            ∑ i ∈ t, w i = 1 ∧ (∀ i ∈ t, z i ∈ S) ∧ t.centerMass w z = x })

#check (_root_.subset_convexHull ℝ :
  ∀ S : Set (EuclideanSpace ℝ (Fin n)), S ⊆ convexHull ℝ S)

#check (_root_.convexHull_min :
  ∀ {S T : Set (EuclideanSpace ℝ (Fin n))},
    S ⊆ T → Convex ℝ T → convexHull ℝ S ⊆ T)

end Chapter01Definition13Extra1
