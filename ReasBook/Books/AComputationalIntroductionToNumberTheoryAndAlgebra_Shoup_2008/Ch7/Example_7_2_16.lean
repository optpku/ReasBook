/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.GaussianInt

/-!
# Example 7.2.16: the Gaussian integers form an integral domain; their units are `±1`, `±i`

Shoup, Example 7.25 (carried under this item's label `Example 7.2.16`): the set
`ℤ[i] = {a + bi : a, b ∈ ℤ}` is a subring of `ℂ`, the ring of Gaussian integers. Since `ℂ` is a
field it has no zero divisors, so `ℤ[i]` has none either, hence `ℤ[i]` is an integral domain. Its
units are then determined: a unit satisfies `α·α′ = 1`, so `N(α)·N(α′) = 1` and `N(α) = 1`; writing
`α = a + bi` gives `a² + b² = 1`, so `α = ±1` or `α = ±i`, and these are all units.

This item introduces no new owner. `ℤ[i]` is mathlib's `GaussianInt := ℤ√(-1)` with its ring,
Euclidean-domain, and nontriviality instances; "`ℤ[i]` is a subring of `ℂ`" is the range of the ring
embedding `GaussianInt.toComplex : ℤ[i] →+* ℂ`; the norm `N` is `Zsqrtd.norm` (`a² + b²` for
`x = a + bi`); `i` is `Zsqrtd.sqrtd`; `IsDomain GaussianInt` is inferred from
`GaussianInt.instEuclideanDomain`; and the four-element unit classification is the reusable fact
`ReasLib.NumberTheory.GaussianInt.isUnit_iff`.
-/

public section

/-
Example 7.2.16
Subring of `ℂ`: the Gaussian integers are the range of `GaussianInt.toComplex`. Integral domain:
`IsDomain GaussianInt` follows from mathlib's Euclidean-domain instance; no local instance is
registered. Norm–unit criterion: `Zsqrtd.norm_eq_one_iff'` at `d = -1`. Units: `±1` and `±i` are
the only units of `ℤ[i]` (`ReasLib.NumberTheory.GaussianInt.isUnit_iff`).
-/
#check @GaussianInt
#check @GaussianInt.toComplex
#check (GaussianInt.toComplex.range : Subring ℂ)
#check (inferInstance : IsDomain GaussianInt)
#check @GaussianInt.instEuclideanDomain
#check @Zsqrtd.norm_eq_one_iff'
#check @ReasLib.NumberTheory.GaussianInt.isUnit_iff

end
