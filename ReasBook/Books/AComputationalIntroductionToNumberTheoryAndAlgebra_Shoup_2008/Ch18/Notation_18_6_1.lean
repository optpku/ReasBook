/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Notation 18.6.1 (Shoup, §18.6): polynomial evaluation `g(τ)`

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.6). Let `F` be
a field, `V` an `F`-vector space, and `τ ∈ L_F(V) = Module.End F V`. For each `i ≥ 0` the
`i`-fold composite `τ ^ i` again lies in `L_F(V)`, with `τ ^ 0` the identity map; for
`g ∈ F[X]`, written `g = ∑ᵢ aᵢ Xⁱ`, the source sets
`g(τ) := ∑ᵢ aᵢ τⁱ ∈ L_F(V)`, so that `g(τ) α = ∑ᵢ aᵢ τⁱ α` for `α ∈ V`.

Mathlib owns this notion: `Module.End F V` carries the algebra structure
`Module.End.instAlgebra`, so `τ ^ i` is ring power and powers with exponent `0` are the identity
endomorphism, and `Polynomial.aeval τ : F[X] →ₐ[F] F[τ]` sends `g ↦ g(τ)`. This file
introduces no new definition or theorem; it records the source presentation as typed checks of
the canonical evaluation API: the finite-sum definition, the value at a vector, monomial
powers, the identity (power `0`), and the constant-polynomial clause.
-/

public section

open Polynomial

namespace Polynomial

universe u

variable {F : Type u} {V : Type u} [Field F] [AddCommGroup V] [Module F V]
  (τ : Module.End F V) (g : F[X])

/-
Notation 18.6.1. Polynomial evaluation `g(τ)`, definition side.
-/
#check (Polynomial.aeval_eq_sum_range (x := τ) (p := g) :
  Polynomial.aeval τ g = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i • τ ^ i)

/-
Notation 18.6.1. Polynomial evaluation `g(τ)`, definition side (term form).
-/
#check (Polynomial.aeval τ g : Module.End F V)

/-
Notation 18.6.1. The value of `g(τ)` at `α ∈ V` as a finite sum of coefficient-scaled
composites `a • τ ^ i α`.
-/
#check (Polynomial.aeval_endomorphism (R := F) (f := τ) (p := g) :
  ∀ α : V, Polynomial.aeval τ g α = g.sum fun i a => a • (τ ^ i) α)

/-
Notation 18.6.1. The value of `g(τ)` at `α ∈ V` in coefficient-range form: the
finite-sum expansion of `g(τ)` applied to `α`.
-/
#check (Polynomial.aeval_eq_sum_range (x := τ) (p := g) :
  Polynomial.aeval τ g = ∑ i ∈ Finset.range (g.natDegree + 1), g.coeff i • τ ^ i)

/-
Notation 18.6.1. The `i`-fold composite `τ ^ i` is again a linear transformation.
-/
#check (τ ^ (3 : ℕ) : Module.End F V)

/-
Notation 18.6.1. Monomial evaluation: `(X ^ k)(τ) = τ ^ k`.
-/
#check (fun (k : ℕ) => Polynomial.aeval_X_pow (x := τ) (n := k) :
  ∀ k : ℕ, Polynomial.aeval τ ((Polynomial.X : F[X]) ^ k) = τ ^ k)

/-
Notation 18.6.1. `τ ^ 0` is the identity map, i.e. `aeval τ 1 = 1`.
-/
#check (Polynomial.aeval_one (x := τ) : Polynomial.aeval τ (1 : F[X]) = 1)

/-
Notation 18.6.1. Power `0` of an endomorphism is the identity endomorphism.
-/
#check (pow_zero τ : τ ^ 0 = 1)

/-
Notation 18.6.1. The scalar action on endomorphisms is multiplication by the identity, so a
constant polynomial `C a` evaluates to `a • 1`.
-/
#check (Module.algebraMap_end_eq_smul_id (R := F) (S := F) (M := V) :
  ∀ a : F, algebraMap F (Module.End F V) a = a • LinearMap.id)

/-
Notation 18.6.1. Constant polynomial clause: `(C a)(τ) = a • 1`, matching `a τ ^ 0`.
-/
#check (fun (τ : Module.End F V) (a : F) => Polynomial.aeval_C (x := τ) (r := a) :
  ∀ (τ : Module.End F V) (a : F), Polynomial.aeval τ (Polynomial.C a) = a • 1)

end Polynomial
