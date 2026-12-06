/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_4_1

/-!
# Proposition 18.4.1 (Shoup, §18.4): beyond sparse matrices

Shoup (§18.4) compares the annihilating-polynomial algorithms for `τ(γ) = δ` with Gaussian
elimination. Besides sparse matrices, the algorithms are more efficient whenever `τ` can be
evaluated in `o(ℓ²)` operations in `F` and/or represented using space for `o(ℓ²)` elements of `F`;
in either case one obtains a time and/or space improvement over Gaussian elimination. The source
also gives applications where `τ` is not sparse but has special structure admitting subquadratic
evaluation and storage.

This file states the comparison, not a concrete algorithm, as order relations between cost models
`ℕ → ℝ` indexed by the dimension `ℓ`. Gaussian elimination at scale `ℓ^e` (`e ≥ 2`) is modelled by
the absolute scale `ℓ ↦ ℓ ^ e`; the source's `Ω(ℓ^e)` lower bound on the Gaussian route is recorded
as the one-sided lower bound `gaussianScale e =O[atTop] gaussianCost`, together with
`quadraticScale =O[atTop] gaussianScale e` for `2 ≤ e`. The subquadratic hypothesis on `τ` is
`IsSubquadratic cost`, i.e. `cost =o[atTop] quadraticScale`, for whichever cost model (evaluation
count or storage count) the source's “and/or” wording supplies. The narrative example of a
non-sparse but structured matrix specifies no concrete matrix, so it is recorded here as
motivation rather than as an unchecked theorem.
-/

open Filter Asymptotics


public section

namespace AnnihilatingPolynomial

/-- An operation or storage cost model, indexed by the dimension `ℓ = dim V`: the number of
operations in `F` needed to evaluate a map, or the number of elements of `F` needed to store it.
Gaussian elimination's running time and storage use the same index type. -/
abbrev OperationCost : Type := ℕ → ℝ

/-- The quadratic scale `ℓ ↦ ℓ ^ 2` of the source's `o(ℓ²)` and `Ω(ℓ²)`. -/
noncomputable def quadraticScale (ell : ℕ) : ℝ := (ell : ℝ) ^ 2

/-- Defining equation of the quadratic scale: `quadraticScale ell = ℓ ^ 2`. -/
theorem quadraticScale_def (ell : ℕ) : quadraticScale ell = (ell : ℝ) ^ 2 :=
  sorry

/-- The scale `ℓ ↦ ℓ ^ (e : ℝ)` of Gaussian elimination, `e ≥ 2` corresponding to the source's
`Ω(ℓ³)` time and `Ω(ℓ²)` space comparisons. -/
noncomputable def gaussianScale (e : ℝ) (ell : ℕ) : ℝ := (ell : ℝ) ^ (e : ℝ)

/-- Defining equation of the Gaussian scale: `gaussianScale e ell = ℓ ^ (e : ℝ)`. -/
theorem gaussianScale_def (e : ℝ) (ell : ℕ) : gaussianScale e ell = (ell : ℝ) ^ (e : ℝ) :=
  sorry

/-- A cost model is subquadratic when it is `o(ℓ²)`: `f =o[atTop] quadraticScale`. This is the
source's condition that `τ` can be evaluated or represented in `o(ℓ²)` operations or space. -/
def IsSubquadratic (f : OperationCost) : Prop :=
  f =o[atTop] quadraticScale

/-- Defining unfolding of the subquadratic predicate: `f` is subquadratic exactly when
`f =o[atTop] quadraticScale`. -/
theorem isSubquadratic_iff (f : OperationCost) :
    IsSubquadratic f ↔ f =o[atTop] quadraticScale :=
  sorry

/-- A subquadratic cost is in particular `O(ℓ²)`, so the little-o branch can be compared with
Gaussian costs through the quadratic scale. -/
theorem IsSubquadratic.isBigO (f : OperationCost) (h : IsSubquadratic f) :
    f =O[atTop] quadraticScale :=
  sorry

/-- The quadratic scale is `O(ℓ ^ e)` for `2 ≤ e`. -/
theorem quadraticScale_isBigO_gaussianScale (e : ℝ) (he : 2 ≤ e) :
    quadraticScale =O[atTop] gaussianScale e :=
  sorry

/-- Proposition 18.4.1 (1), time clause (Shoup, §18.4): a subquadratic evaluation cost improves
on Gaussian-elimination time. If evaluating `τ` needs `o(ℓ²)` operations in `F`, i.e.
`IsSubquadratic timeCost`, and Gaussian elimination's time `gaussianTime` dominates the scale
`ℓ ^ e` with `2 ≤ e` — recorded as `quadraticScale =O[atTop] gaussianScale e` together with
`gaussianScale e =O[atTop] gaussianTime`, which covers the source's `Ω(ℓ³)` time — then
`timeCost =O[atTop] gaussianTime`. -/
theorem subquadratic_evaluation_improves_time (timeCost gaussianTime : OperationCost) {e : ℝ}
    (he : 3 ≤ e)
    (hCost : IsSubquadratic timeCost)
    (hGauss : quadraticScale =O[atTop] gaussianScale e)
    (hGaussian : gaussianScale e =O[atTop] gaussianTime) :
    (fun ell => quadraticScale ell + (ell : ℝ) * timeCost ell)
      =o[atTop] gaussianTime :=
  sorry

/-- Proposition 18.4.1 (2), space clause (Shoup, §18.4): a subquadratic storage cost improves on
the space used by Gaussian elimination. If representing `τ` needs space for `o(ℓ²)` elements of
`F`, i.e. `IsSubquadratic storageCost`, and Gaussian elimination's storage `gaussianSpace`
dominates the scale `ℓ ^ e` with `2 ≤ e` — recorded as
`quadraticScale =O[atTop] gaussianScale e` together with
`gaussianScale e =O[atTop] gaussianSpace`, which covers the source's `Ω(ℓ²)` space — then
`storageCost =O[atTop] gaussianSpace`. Non-sparse maps with special structure may admit such
subquadratic representation and evaluation; the source gives no concrete matrix, so that part is
documented rather than formalized. -/
theorem subquadratic_storage_improves_space (storageCost gaussianSpace : OperationCost) {e : ℝ}
    (he : 2 ≤ e)
    (hCost : IsSubquadratic storageCost)
    (hGauss : quadraticScale =O[atTop] gaussianScale e)
    (hGaussian : gaussianScale e =O[atTop] gaussianSpace) :
    (fun ell : ℕ => (ell : ℝ) + storageCost ell) =o[atTop] gaussianSpace :=
  sorry

end AnnihilatingPolynomial

end
