/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Bounds.Defs

/-!
# Proposition 7.5.2: `aR` is the smallest ideal containing `a`

Shoup, §7.3 Ideals and quotient rings: the ideal `aR = {a * r : r ∈ R}` is the smallest ideal of
`R` containing `a`, and, since `R` is commutative, it may also be written `Ra = {r * a : r ∈ R}`.

The canonical owner of `aR` is mathlib's `Ideal.span ({a} : Set R)`. The source's explicit set
formula is the range of the linear map `LinearMap.mulLeft R a` (`r ↦ a * r`), a specialization of
`LinearMap.range_toSpanSingleton`. "Smallest" is stated over *all* ideals of `R` as
`IsLeast {I : Ideal R | a ∈ I} (Ideal.span ({a} : Set R))`. All bodies are `:= sorry`: this is the
statement stage.
-/

public section

universe u

namespace Ideal

/-- Source formula `aR = {a * r : r ∈ R}`: `Ideal.span ({a} : Set R)` is the range of the linear
map `r ↦ a * r`, a `CommRing` specialization of `LinearMap.range_toSpanSingleton`. -/
theorem span_singleton_eq_mulLeft_range {R : Type u} [CommRing R] (a : R) :
    Ideal.span ({a} : Set R) = LinearMap.range (LinearMap.mulLeft R a) :=
  sorry

/-- **Proposition 7.5.2** (1): `Ideal.span ({a} : Set R)`, the ideal `aR`, contains `a`. -/
theorem generator_mem_span_singleton {R : Type u} [CommRing R] (a : R) :
    a ∈ Ideal.span ({a} : Set R) :=
  sorry

/-- **Proposition 7.5.2** (2): every ideal of `R` containing `a` contains all of `aR`, i.e. `aR` is
contained in each ideal `I` with `a ∈ I`. This is `Ideal.span_singleton_le_iff_mem` applied to `a`. -/
theorem span_singleton_le_of_mem {R : Type u} [CommRing R] (a : R) (I : Ideal R) (ha : a ∈ I) :
    Ideal.span ({a} : Set R) ≤ I :=
  sorry

/-- **Proposition 7.5.2** (3): `aR = Ideal.span ({a} : Set R)` is the smallest ideal of `R`
containing `a`, the least element of the set of all ideals of `R` that contain `a`. -/
theorem isLeast_span_singleton {R : Type u} [CommRing R] (a : R) :
    IsLeast {I : Ideal R | a ∈ I} (Ideal.span ({a} : Set R)) :=
  sorry

end Ideal

end
