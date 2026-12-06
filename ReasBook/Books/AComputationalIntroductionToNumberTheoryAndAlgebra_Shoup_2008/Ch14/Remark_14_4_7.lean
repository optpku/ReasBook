/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_4_1

/-!
# Remark 14.4.7: coordinate vectors with respect to a second basis

Shoup, §14.2 "Matrices and linear maps": let `N` be another `R`-module and let
`𝒯 = {β_j}_{j=1}^{n}` be a basis of `N` with `n > 0`. Just as for the basis `S` of `M`, every
`β ∈ N` has a unique coordinate vector `Vec_𝒯(β) ∈ R^{1×n}` relative to `𝒯`. The map
`β ↦ Vec_𝒯(β)` is the inverse of the coefficient map `ε` of Theorem 13.14 (printed as Theorem
13.4.1), matching the source heading `(ε in Theorem 13.14)`.

In Lean, `Vec_𝒯` is the bundled linear equivalence
`Module.Basis.coordVec b : N ≃ₗ[R] (Fin n → R)` of Definition 14.4.2, applied to the second
basis `b` of `N`; the row-vector space `R^{1×n}` is represented by the function space
`Fin n → R`. Its coefficient rule is `Module.Basis.coordVec_apply`, while its inverse (the `ε`
side `c ↦ ∑ i, c i • b i`) is given by `Module.Basis.coordVec_symm_apply`. The positive length
`n > 0` of the source does not affect the coordinate map, so it is not a hypothesis here.
-/

public section

open Module

namespace Module.Basis

/-
Remark 14.4.7. For a second basis `T = b : Module.Basis (Fin n) R N` of the `R`-module `N`, the
coordinate vector of `β : N` is `Vec_T(β) = Module.Basis.coordVec b β ∈ R^{1×n}` (the function
space `Fin n → R`); its coefficient rule is `coordVec_apply`, its inverse is the coefficient map
`ε` of Theorem 13.4.1 (`coordVec_symm_apply`, `basisCoefficientEquiv`), and the coefficient tuple
is unique (`exists_unique_basis_coefficients`). The source's `n > 0` is not needed.
-/

#check @Module.Basis.coordVec
#check @Module.Basis.coordVec_apply
#check @Module.Basis.coordVec_symm_apply
#check @Module.Basis.basisCoefficientEquiv
#check @Module.Basis.exists_unique_basis_coefficients

end Module.Basis

end
