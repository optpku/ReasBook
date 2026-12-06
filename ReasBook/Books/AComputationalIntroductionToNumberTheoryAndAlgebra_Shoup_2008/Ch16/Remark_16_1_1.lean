/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_1_2

/-!
# Remark 16.1.1

"A computational introduction to number theory and algebra", §16.1 (*Algebras*). The item reads:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 440.



and is followed in the source by the printed `Theorem 16.3`: if `R` is a field, then an `R`-algebra
is either the trivial ring or contains an isomorphic copy of `R` as a subring.

The structure map `τ` is `algebraMap R E`. The trivial branch is `Subsingleton E`; the injective
branch is `Function.Injective (algebraMap R E)`. Both clauses of the remark, together with the copy
of `R` inside `E`, are already owned by the sibling item `Theorem 16.1.2`. This remark is pure
canonical reuse, so the labeled entry below is a `#check` block over that owner.
-/

/-! Remark 16.1.1: over a field `R` with structure map `τ = algebraMap R E`, either `E` is trivial
or `τ` is injective, and in the injective case `E` contains an isomorphic copy of `R` as a subring
(the `Subalgebra` range `(Algebra.ofId R E).range` with `R ≃ₐ[R] (Algebra.ofId R E).range`, and the
`Subring` range restricted map). -/

#check @field_algebra_subsingleton_or_algebraMap_injective
#check @field_algebra_algebraMap_injective_of_not_subsingleton
#check @field_algebra_algebraMap_algEquiv_range
#check @field_algebra_algebraMap_subring_range_injective
#check @AlgEquiv.ofInjective
