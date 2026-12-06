/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Defs

/-!
# Exercise 19.4.2: transitivity of the norm and the trace

Let `E` be a finite extension of a finite field `F`, and let `K` be an intermediate
field. The source exercise (EXERCISE 19.7) states, for every `α ∈ E`,
`N_{E/F}(α) = N_{K/F}(N_{E/K}(α))` and `Tr_{E/F}(α) = Tr_{K/F}(Tr_{E/K}(α))`.

The canonical owners are mathlib's `Algebra.norm_norm` and `Algebra.trace_trace`; here
they are specialized to the bundled intermediate field `K : IntermediateField F E`.
-/

public section

namespace Ch19.Exercise_19_4_2

universe u

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

/-- Exercise 19.4.2 (1): if `E/F` is a finite extension of a finite field `F` and
`K` is an intermediate field, then for every `α ∈ E` the field norm is transitive,
`N_{E/F}(α) = N_{K/F}(N_{E/K}(α))`. -/
theorem norm_norm_eq (K : IntermediateField F E) [FiniteDimensional F K]
    [FiniteDimensional F E] (α : E) :
    Algebra.norm F α = Algebra.norm F (Algebra.norm K α : K) :=
  sorry

/-- Exercise 19.4.2 (2): if `E/F` is a finite extension of a finite field `F` and
`K` is an intermediate field, then for every `α ∈ E` the field trace is transitive,
`Tr_{E/F}(α) = Tr_{K/F}(Tr_{E/K}(α))`. -/
theorem trace_trace_eq (K : IntermediateField F E) [FiniteDimensional F K]
    [FiniteDimensional F E] (α : E) :
    Algebra.trace F E α = Algebra.trace F K (Algebra.trace K E α) :=
  sorry

end Ch19.Exercise_19_4_2
