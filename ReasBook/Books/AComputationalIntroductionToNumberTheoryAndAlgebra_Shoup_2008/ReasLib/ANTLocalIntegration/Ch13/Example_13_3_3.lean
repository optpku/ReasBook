/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Module.MultiplicationMap

/-!
# Integer `k`-multiplication maps as `R`-linear maps (Example 13.3.3)

For an `R`-module `M` and an integer `k`, the `k`-multiplication map on `M` sends `α` to the
`k`-fold multiple `k • α`. Written through scalar multiplication of the module, it is the map
`α ↦ (k : R) • α`, whose image is the submodule `kM` spanned by the multiples of `k` and whose
kernel is the submodule `M{k}` of elements annihilated by `k`.
-/

@[expose] public section

universe u v

namespace Ch13

section Module

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- Example 13.3.3: the `k`-multiplication map `α ↦ k • α` on an `R`-module `M`, for an
integer `k`, is an `R`-linear endomorphism; this is the bundled `R`-linear map whose image is
`kM` and whose kernel is `M{k}`. -/
def intMult (k : ℤ) : M →ₗ[R] M :=
  LinearMap.multiplicationMap (k : R)

/-- Example 13.3.3: the `k`-multiplication map sends `α` to `k • α`. -/
theorem intMult_apply (k : ℤ) (α : M) : intMult (R := R) k α = (k : R) • α :=
  sorry

/-- Example 13.3.3 (1): the image `kM` of the `k`-multiplication map is the submodule of `M`
spanned by the multiples `{k • β | β : M}`. -/
theorem intMult_range (k : ℤ) :
    LinearMap.range (intMult (R := R) k) =
      Submodule.span R (Set.range fun β : M ↦ (k : R) • β) :=
  sorry

/-- Example 13.3.3 (2): the kernel `M{k}` of the `k`-multiplication map is the submodule of
elements annihilated by `(k : R)`, namely `Submodule.torsionBy R M (k : R)`. -/
theorem intMult_ker (k : ℤ) :
    LinearMap.ker (intMult (R := R) k) = Submodule.torsionBy R M (k : R) :=
  sorry

end Module

end Ch13

end
