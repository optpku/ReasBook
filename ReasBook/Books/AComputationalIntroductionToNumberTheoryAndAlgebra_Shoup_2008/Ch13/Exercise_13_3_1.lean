/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Module.Equiv

/-!
# Exercise 13.3.1: "is isomorphic to" is an equivalence relation on `R`-modules

Shoup, Exercise 13.4 (carried under this item's label `Exercise 13.3.1`): the "is isomorphic to"
relation `≅` on `R`-modules is an equivalence relation. That is, for all `R`-modules
`M₁, M₂, M₃`:

(a) `M₁ ≅ M₁` (reflexivity);
(b) `M₁ ≅ M₂` implies `M₂ ≅ M₁` (symmetry);
(c) `M₁ ≅ M₂` and `M₂ ≅ M₃` implies `M₁ ≅ M₃` (transitivity).

The relation is read propositionally as `Nonempty (M ≃ₗ[R] N)`, the existence of an `R`-linear
isomorphism; the three clauses are stated by the shared declarations
`Module.nonempty_linearEquiv_refl`, `Module.nonempty_linearEquiv_symm`, and
`Module.nonempty_linearEquiv_trans`.
-/

open scoped LinearEquiv

universe u v w z

/- Exercise 13.3.1 (a): reflexivity of `≅` on `R`-modules, over a ring `R` and additive
commutative groups `M₁`. -/
#check (Module.nonempty_linearEquiv_refl :
  ∀ {R : Type u} [Ring R] {M₁ : Type v} [AddCommGroup M₁] [Module R M₁],
    Nonempty (M₁ ≃ₗ[R] M₁))

/- Exercise 13.3.1 (b): symmetry of `≅` on `R`-modules, over a ring `R` and additive
commutative groups `M₁`, `M₂`. -/
#check (Module.nonempty_linearEquiv_symm :
  ∀ {R : Type u} [Ring R] {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂],
    (M₁ ≃ₗ[R] M₂) → Nonempty (M₂ ≃ₗ[R] M₁))

/- Exercise 13.3.1 (c): transitivity of `≅` on `R`-modules, over a ring `R` and additive
commutative groups `M₁`, `M₂`, `M₃`. -/
#check (Module.nonempty_linearEquiv_trans :
  ∀ {R : Type u} [Ring R] {M₁ : Type v} {M₂ : Type w} {M₃ : Type z}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃],
    (M₁ ≃ₗ[R] M₂) → (M₂ ≃ₗ[R] M₃) → Nonempty (M₁ ≃ₗ[R] M₃))
