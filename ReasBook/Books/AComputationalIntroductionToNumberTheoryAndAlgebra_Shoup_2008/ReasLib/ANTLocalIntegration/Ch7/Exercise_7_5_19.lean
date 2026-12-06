/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Exercise 7.5.19: products of ideals

Shoup, Exercise 7.41 (carried under this item's label `Exercise 7.5.19`): for ideals `I` and `J` of
a commutative ring `R` with unity, with the ring-theoretic product from Exercise 7.2, the product
`IJ` is an ideal; when `I = aR` and `J = bR` are principal then `IJ = abR` and is principal;
`IJ ⊆ I ∩ J`; and if `I + J = R` then `IJ = I ∩ J`.

The canonical owner is mathlib's bundled ideal product `I * J : Ideal R`, with the ideal sum
`I ⊔ J` for `I + J` and `I ⊓ J` for `I ∩ J`. The statements below are source-facing specializations
of `Ideal.mul_le_inf`, `Ideal.mul_eq_inf_of_coprime` and `Ideal.span_singleton_mul_span_singleton`.
-/

public section

universe u

namespace Ch7

/-- Exercise 7.5.19 (a): with the ring-theoretic product of Exercise 7.2, the product `IJ` of two
ideals is an ideal of `R`. In the finite-sum carrier `a₁ * b₁ + ⋯ + aₖ * bₖ` with `aᵢ ∈ I`
and `bᵢ ∈ J` (the empty sum giving `0 ∈ I * J`), every such element lies in `I * J`. -/
theorem exercise_7_5_19_sum_mul_mem {R : Type u} [CommRing R] (I J : Ideal R)
    {ι : Type} (s : Finset ι) (a b : ι → R) (ha : ∀ i ∈ s, a i ∈ I) (hb : ∀ i ∈ s, b i ∈ J) :
    (∑ i ∈ s, a i * b i) ∈ I * J :=
  sorry

/-- Companion to Exercise 7.5.19 (a): the single-term case of the finite-sum product carrier —
the product of `a ∈ I` and `b ∈ J` lies in the bundled ideal `I * J`. -/
theorem mul_mem_mul_of_mem_ideal {R : Type u} [CommRing R] (I J : Ideal R)
    {a b : R} (ha : a ∈ I) (hb : b ∈ J) : a * b ∈ I * J :=
  sorry

/-- Exercise 7.5.19 (b): if `I = aR` and `J = bR` are principal, then `IJ = abR`, which is
principal with generator `a * b`. -/
theorem exercise_7_5_19_span_mul_span {R : Type u} [CommRing R] (I J : Ideal R)
    (a b : R) (hI : I = Ideal.span {a}) (hJ : J = Ideal.span {b}) :
    I * J = Ideal.span {a * b} :=
  sorry

/-- Exercise 7.5.19 (c): the ring-theoretic product is contained in the intersection,
`IJ ⊆ I ∩ J`. -/
theorem exercise_7_5_19_mul_le_inf {R : Type u} [CommRing R] (I J : Ideal R) :
    I * J ≤ I ⊓ J :=
  sorry

/-- Exercise 7.5.19 (d): if `I + J = R`, i.e. `I ⊔ J = ⊤`, then the product equals the
intersection, `IJ = I ∩ J`. -/
theorem exercise_7_5_19_mul_eq_inf {R : Type u} [CommRing R] (I J : Ideal R)
    (h : I ⊔ J = ⊤) : I * J = I ⊓ J :=
  sorry

end Ch7

end
