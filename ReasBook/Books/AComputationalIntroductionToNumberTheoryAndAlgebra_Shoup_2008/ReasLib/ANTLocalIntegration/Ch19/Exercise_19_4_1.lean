/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs

/-!
# Exercise 19.4.1: norm and trace of base-field elements

Let `E` be a finite extension of a finite field `F`. For `a ∈ F`, the source exercise
(EXERCISE 19.6) states the Galois-conjugate formulas
`N_{E/F}(a) = a ^ ℓ` and `Tr_{E/F}(a) = ℓ • a`, where `ℓ = [E : F]`.

The canonical owners are mathlib's `Algebra.norm F` and `Algebra.trace F E`; the source's
degree `ℓ` is `Module.finrank F E`, and its `a ∈ F` appears as `algebraMap F E a`.
-/

public section

namespace Ch19.Exercise_19_4_1

universe u

/-- Exercise 19.4.1 (1): for a finite extension `E/F` of finite fields of degree `ℓ` and
`a ∈ F`, the field norm satisfies `N_{E/F}(a) = a ^ Module.finrank F E`. -/
theorem norm_algebraMap_eq_pow {F E : Type u} [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] [FiniteDimensional F E] (a : F) :
    Algebra.norm F (algebraMap F E a) = a ^ Module.finrank F E :=
  sorry

/-- Exercise 19.4.1 (2): for a finite extension `E/F` of finite fields of degree `ℓ` and
`a ∈ F`, the field trace satisfies `Tr_{E/F}(a) = Module.finrank F E • a`. -/
theorem trace_algebraMap_eq_smul {F E : Type u} [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] [FiniteDimensional F E] (a : F) :
    Algebra.trace F E (algebraMap F E a) = Module.finrank F E • a :=
  sorry

end Ch19.Exercise_19_4_1
