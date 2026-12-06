/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Pi

/-!
# Example 13.1.2: the tuple space `R^{×n}` is an `R`-module

Shoup, **Example 13.1.2** (numbered Example 13.2 in the source, section 13.1): for a
commutative ring `R`, the set `R^{×n}` of all `n`-tuples of elements of `R` is an
`R`-module, with addition and scalar multiplication defined component-wise.

In Lean the tuple space is the constant family `Fin n → R`, exposed as `Ch13.Tuple n R`.
Mathlib owns the module structure through `Function.module`, and the component-wise
operation laws through `Pi.add_apply` and `Pi.smul_apply`; the declarations below are
thin source-facing bridges to those owners, and no new module instance is registered.
-/

universe u

namespace Ch13

/-- The carrier `R^{×n}` of `n`-tuples of elements of `R`, represented as the constant
family `Fin n → R`; an `n`-tuple is a function on the index set `Fin n`. -/
public abbrev Tuple (n : ℕ) (R : Type u) := Fin n → R

/-- Example 13.1.2: for a commutative ring `R`, the tuple space `R^{×n}` is an
`R`-module. The structure is mathlib's canonical `Function.module` instance, found by
typeclass inference rather than re-registered here. -/
public def example_13_1_2_module (n : ℕ) (R : Type u) [CommRing R] :
    Module R (Tuple n R) :=
  inferInstance

/-- Example 13.1.2: addition on `R^{×n}` is defined component-wise: for
`α = (a₁, …, aₙ)` and `β = (b₁, …, bₙ)`, the `i`-th entry of `α + β` is `aᵢ + bᵢ`.
This is the canonical identity `Pi.add_apply`. -/
public theorem example_13_1_2_add_apply {n : ℕ} {R : Type u} [CommRing R]
    (a b : Tuple n R) (i : Fin n) : (a + b) i = a i + b i := sorry

/-- Example 13.1.2: scalar multiplication on `R^{×n}` is defined component-wise: for
`c ∈ R` and `α = (a₁, …, aₙ)`, the `i`-th entry of `cα` is `c aᵢ`. This is the
canonical identity `Pi.smul_apply`. -/
public theorem example_13_1_2_smul_apply {n : ℕ} {R : Type u} [CommRing R]
    (c : R) (a : Tuple n R) (i : Fin n) : (c • a) i = c • a i := sorry

end Ch13
