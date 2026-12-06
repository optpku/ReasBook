/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Finite.Trace

/-!
# Surjectivity of the field trace

For a finite separable extension `E/F`, the field trace `Algebra.trace F E` is an
`F`-linear map from `E` onto `F`. In particular, for a finite extension of finite
fields, it is the sum of the Frobenius conjugates, which recovers the textbook
presentation of `Tr_{E/F}`.
-/

@[expose] public section

open Algebra (trace)

universe u

/-- Theorem 19.4.4: the field trace `Algebra.trace F E`, already an `F`-linear map
`E →ₗ[F] F`, is surjective for every finite-dimensional separable extension `E/F`;
in particular this holds when `E/F` is an extension of finite fields. -/
theorem Algebra.trace_surjective_of_finite {F E : Type u} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    Function.Surjective (Algebra.trace F E) :=
  by
    exact Algebra.trace_surjective F E

/-- In the finite-field setting, the trace of `x : E` over `F` agrees with the sum of
the Frobenius conjugates `x ^ Nat.card F ^ i` over `i < [E : F]`. -/
theorem FiniteField.algebraMap_trace_eq_sum_pow_of_finite {F E : Type u} [Field F] [Field E]
    [Algebra F E] [Finite F] [Finite E] [FiniteDimensional F E] (x : E) :
    algebraMap F E (Algebra.trace F E x) =
      ∑ i ∈ Finset.range (Module.finrank F E), x ^ Nat.card F ^ i :=
  by
    exact FiniteField.algebraMap_trace_eq_sum_pow F E x

/-- Source specialization to two finite fields (PDF p. 537). -/
theorem FiniteField.trace_surjective_on_base {F E : Type u} [Field F] [Field E]
    [Finite F] [Finite E] [Algebra F E] :
    Function.Surjective (Algebra.trace F E) := Algebra.trace_surjective F E
