/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Exercise 16.10.6

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*), printed as `Exercise 16.15` in the source:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 462.


Mathlib owns this object: for a field extension `E / F`, the set `{x : E | IsAlgebraic F x}` of
elements algebraic over `F` is packaged as the bundled intermediate field `algebraicClosure F E`,
defined as the integral closure `integralClosure F E` upgraded to an intermediate field. Being an
`IntermediateField F E`, it is by construction a subfield of `E` with the base field `F` embedded,
so both source clauses — "is a subfield of `E`" and "containing `F`" — are consequences of that
canonical owner. The membership spec `mem_algebraicClosure_iff` recovers the source's defining set,
and `algebraicClosure.isAlgebraic` records that its carrier is genuinely algebraic over `F`.
-/

@[expose] public section

universe u v

open IntermediateField

namespace Ch16

variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]

/-- Exercise 16.10.6 (1): the set of all elements of `E` that are algebraic over `F` is exactly
the carrier of the intermediate field `algebraicClosure F E`. -/
theorem algebraicElements_iff (x : E) : x ∈ algebraicClosure F E ↔ IsAlgebraic F x := sorry

/-- Exercise 16.10.6 (2): the intermediate field of elements algebraic over `F` contains `F`,
expressed order-theoretically in `IntermediateField F E` as `⊥ ≤ algebraicClosure F E`. -/
theorem algebraicClosure_bot_le : (⊥ : IntermediateField F E) ≤ algebraicClosure F E := sorry

/-- Exercise 16.10.6 (2), element form: every element in the image of `F` in `E` is algebraic
over `F`, hence lies in `algebraicClosure F E`. -/
theorem algebraMap_mem_algebraicClosure (x : F) :
    algebraMap F E x ∈ algebraicClosure F E := sorry

/-- Exercise 16.10.6 (3): the subfield of `E` consisting of the elements algebraic over `F` has
carrier exactly `{x : E | IsAlgebraic F x}`; the subfield-of-`E` structure is carried by
`(algebraicClosure F E).toSubfield`. -/
theorem algebraicClosure_toSubfield_carrier :
    ((algebraicClosure F E).toSubfield : Set E) = {x : E | IsAlgebraic F x} := sorry

/-- Exercise 16.10.6 (3), element form: `x` lies in the subfield
`(algebraicClosure F E).toSubfield` of `E` exactly when `x` is algebraic over `F`. -/
theorem mem_algebraicClosure_toSubfield_iff (x : E) :
    x ∈ (algebraicClosure F E).toSubfield ↔ IsAlgebraic F x := sorry

-- Canonical mathlib owners of the source's "set of algebraic elements": the bundled
-- intermediate field, its membership spec, and the `F`-containment / algebraicity facts,
-- reused directly by the declarations above.
#check @algebraicClosure
#check @mem_algebraicClosure_iff
#check @mem_algebraicClosure_iff'
#check @le_algebraicClosure
#check @le_algebraicClosure_iff
#check @algebraicClosure.isAlgebraic
#check @isAlgebraic_algebraMap

end Ch16
