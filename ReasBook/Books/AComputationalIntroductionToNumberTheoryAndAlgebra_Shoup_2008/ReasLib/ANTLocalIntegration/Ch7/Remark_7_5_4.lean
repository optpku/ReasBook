/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Remark 7.5.4: multiplying cosets in `R / I`

Shoup, §7.3 Ideals and quotient rings:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 205.





The displayed definition of the product `[a]_I * [b]_I` occurs after this remark, so it is not
part of this item. The remark's substantive premise is that an ideal `I` is closed under
multiplication by ambient elements, here expressed by `I * ⊤ = I` together with the pointwise
form `a ∈ I → r ∈ R → a * r ∈ I`. Well-definedness of representative multiplication on
the quotient is recorded as containment of the quotient congruence in the kernel of the
quotient map. Mathlib's `R ⧸ I` already carries multiplication through
`Ideal.Quotient.ring`, with the representative law `RingCon.coe_mul`; the labeled entries
below expose that existing surface and do not introduce a new quotient-ring structure.
-/

public section

universe u

namespace Ch7

open Ideal

variable {R : Type u} [CommRing R]

/-- Remark 7.5.4: the closure of an ideal under multiplication by elements of `R`, stated as
`I * ⊤ = I`; equivalently every product `a * r` with `a ∈ I` and `r ∈ R` lies in `I`. -/
theorem remark_7_5_4_closure (I : Ideal R) : I * ⊤ = I :=
  sorry

/-- Remark 7.5.4 (1): an ideal is closed under right multiplication by ambient elements,
`a ∈ I → a * r ∈ I`. -/
theorem remark_7_5_4_mul_mem (I : Ideal R) {a : R} (ha : a ∈ I) (r : R) : a * r ∈ I :=
  sorry

/-- Remark 7.5.4 (2): equivalent representatives `a` and `b` modulo `I` have equivalent
products with every representative `c`, since `a - b ∈ I` implies
`(a - b) * c = a * c - b * c ∈ I`. This is the formal well-definedness premise for defining
multiplication on the quotient `R ⧸ I`. -/
theorem remark_7_5_4_mul_respects (I : Ideal R) {a b : R} (h : a - b ∈ I) (c : R) :
    a * c - b * c ∈ I :=
  sorry

/-- Remark 7.5.4 (3): multiplication of cosets in `R ⧸ I` on representatives is
`[a]_I * [b]_I = [a * b]_I`, i.e.
`Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b`. -/
theorem remark_7_5_4_mk_mul (I : Ideal R) (a b : R) :
    Ideal.Quotient.mk I (a * b) = Ideal.Quotient.mk I a * Ideal.Quotient.mk I b :=
  sorry

/-- Remark 7.5.4 (4): the multiplication inherited by `R ⧸ I` is commutative, as required
in the commutative-ring setting of the source. -/
theorem remark_7_5_4_mul_comm (I : Ideal R) (x y : R ⧸ I) : x * y = y * x :=
  sorry

end Ch7

end
