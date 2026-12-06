/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_6_1
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Theorem 18.6.2 (Shoup, §18.6): polynomial evaluation is additive and scalar-linear

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6). Let `F` be
a field, `V` an `F`-vector space, `τ ∈ L_F(V) = Module.End F V`, `c ∈ F`, and `g h ∈ F[X]`.
With `g(τ)` denoting the evaluated endomorphism of Notation 18.6.1 (i.e. `Polynomial.aeval τ g`),
the source records:

(i) `g(τ) + h(τ) = (g + h)(τ)`;
(ii) `c · g(τ) = (cg)(τ)`.

These are the addition and algebra-map scalar laws for the `F`-algebra homomorphism
`Polynomial.aeval τ : F[X] →ₐ[F] Module.End F V`, stated at the endomorphism algebra.
-/

public section

open Polynomial

namespace Polynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Theorem 18.6.2 (1) (Shoup, §18.6). For `τ ∈ L_F(V)` and `g h ∈ F[X]`, the endomorphisms
`g(τ) = Polynomial.aeval τ g` and `h(τ)` add to `(g + h)(τ)`. -/
theorem theorem_18_6_2_aeval_add (τ : Module.End F V) (g h : F[X]) :
    aeval τ g + aeval τ h = aeval τ (g + h) :=
  sorry

/-- Theorem 18.6.2 (2) (Shoup, §18.6). For `τ ∈ L_F(V)`, `c ∈ F`, and `g ∈ F[X]`, the scalar
multiple `c · g(τ)` of `g(τ) = Polynomial.aeval τ g` equals `(cg)(τ)`, where `c • g` is the
`F`-scalar action on `F[X]`. -/
theorem theorem_18_6_2_aeval_smul (τ : Module.End F V) (c : F) (g : F[X]) :
    c • aeval τ g = aeval τ (c • g) :=
  sorry

/-- Part (iii) of Shoup Theorem 18.7, extracted separately in the Job data. -/
theorem theorem_18_6_2_aeval_comp (τ : Module.End F V) (g h : F[X]) :
    aeval τ g * aeval τ h = aeval τ (g * h) ∧
      aeval τ (g * h) = aeval τ h * aeval τ g :=
  ⟨aeval_end_comp τ g h, (aeval_end_comp τ g h).symm.trans (aeval_end_comp_comm τ g h)⟩

end Polynomial
