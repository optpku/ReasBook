/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_2

/-!
# Remark 14.4.6: the coordinate vector map is an `R`-module isomorphism

Shoup, §14.2 "Matrices and linear maps": for a finite basis `S = b` of an `R`-module `M`, the
coordinate vector map `Vec_S : M → R^{1×m}` is an `R`-module isomorphism (the inverse of the
isomorphism `ε` of Theorem 13.14). In Lean this is exactly the bundled linear equivalence
`Module.Basis.coordVec b : M ≃ₗ[R] (ι → R)` of Definition 14.4.2, with the row vector space
`R^{1×m}` represented by the function space `ι → R`; the underlying bijectivity is that of the
`LinearEquiv`. Its coefficient rule and inverse rule are the existing companions
`Module.Basis.coordVec_apply` and `Module.Basis.coordVec_symm_apply`, which also exhibit the
`ε` side `c ↦ ∑ i, c i • b i` of the source's inverse statement. The supplied excerpt is
truncated after "is an R-module isomorphism (i", so only this clear clause is recorded here and
`Vec_S` is reused directly rather than redefined.

Remark 14.4.6: `Vec_S : M → R^{1×m}` is an `R`-module isomorphism.
-/

-- Canonical reuse: `Vec_S` is Definition 14.4.2's `Module.Basis.coordVec`, a linear equivalence.
#check @Module.Basis.coordVec
#check @Module.Basis.coordVec_apply
#check @Module.Basis.coordVec_symm_apply
