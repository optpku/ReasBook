/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic

/-!
# The `F[X]`-module structure associated with `τ ∈ L_F(V)` (Shoup, §18.6)

This file records the ambient setup announced in Remark 18.6.4, which introduces the three
following theorems: for `τ ∈ L_F(V)` one uses the associated scalar multiplication `⊙` that
makes `V` into an `F[X]`-module. The raw operation is project-owned as
`AnnihilatingPolynomial.polynomialSmul τ g α = (aeval τ g) • α`, and the resulting
`F[X]`-module on `V` is mathlib's `Module.AEval` (with `τ = φ : V →ₗ[F] V`), whose action
is recorded by `Module.AEval.of_aeval_smul` (and `AnnihilatingPolynomial.polynomialSmul_def`).

The remark asserts no theorem of its own, so this item is a pure canonical-reuse check block.
-/

/- Remark 18.6.4: for each `τ : A` (in particular `τ ∈ L_F(V)`, i.e. `A := Module.End F V`)
the raw "scalar multiplication" `⊙` is `AnnihilatingPolynomial.polynomialSmul τ g α =
(aeval τ g) • α`, and the associated `F[X]`-module structure is `Module.AEval`, with the
identifications `AnnihilatingPolynomial.polynomialSmul_def`, `Module.AEval.of_aeval_smul`,
`Module.AEval.X_smul_of` and the `F[X]`-linear map constructors `LinearMap.ofAEval` /
`LinearEquiv.ofAEval`. The statements of the three following theorems belong to their own
items; none is restated here. -/
#check AnnihilatingPolynomial.polynomialSmul
#check AnnihilatingPolynomial.polynomialSmul_def
#check AnnihilatingPolynomial.polynomialSmul_end
#check Module.AEval
#check Module.AEval.of
#check Module.AEval.of_aeval_smul
#check Module.AEval.instModulePolynomial
#check Module.AEval.X_smul_of
#check LinearMap.ofAEval
#check LinearEquiv.ofAEval
