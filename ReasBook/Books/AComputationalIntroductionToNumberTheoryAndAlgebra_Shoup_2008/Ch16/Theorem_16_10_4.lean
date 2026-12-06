/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Theorem 16.10.4

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*), printed as `THEOREM 16.23` in the source:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 460.



The subfield `F ⊆ K ⊆ E` is the mathlib `IntermediateField` `K` of `E` over `F`; `(E:F)` is
`Module.finrank F E`. The three conclusions are recorded atomically as
`finiteDimensional_right_of_finite`, `finiteDimensional_left_of_finite` and
`finrank_mul_finrank_of_finite`, and packaged as the structure `FiniteExtensionTower` via the
constructor `finiteExtensionTower`. The core owners are the mathlib instances
`IntermediateField.finiteDimensional_left/right` and the tower law
`Module.finrank_mul_finrank`.
-/

@[expose] public section

namespace Ch16

open Module IntermediateField

universe u

noncomputable section

/-- Theorem 16.10.4: a packaged finite extension tower. For a finite extension `E` of a field
`F` and a subfield `K` of `E` containing `F`, it records that `E` is finite over `K`, that `K`
is finite over `F`, and the tower law for the degrees. All fields are proof-only; no data is
introduced by the structure. -/
structure FiniteExtensionTower (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (K : IntermediateField F E) where
  /-- `E` is a finite extension of the intermediate field `K`. -/
  finite_right : FiniteDimensional K E
  /-- The intermediate field `K` is a finite extension of `F`. -/
  finite_left : FiniteDimensional F K
  /-- The tower law in mathlib orientation: `(K:F) * (E:K) = (E:F)`. -/
  finrank_mul : Module.finrank F K * Module.finrank K E = Module.finrank F E

set_option linter.defProp false in
/-- Theorem 16.10.4: for a finite extension `E` of a field `F` and a subfield `K` of `E`
containing `F`, the finiteness of `E` over `K`, the finiteness of `K` over `F`, and the degree
formula all hold; the structure `FiniteExtensionTower` is built from the mathlib finiteness
instances and the tower law. -/
def finiteExtensionTower (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (K : IntermediateField F E) : FiniteExtensionTower F E K where
  finite_right := FiniteDimensional.right F K E
  finite_left := FiniteDimensional.left F K E
  finrank_mul := finrank_mul_finrank F K E

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 460.
 -/
theorem finiteDimensional_right_of_finite (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (K : IntermediateField F E) : FiniteDimensional K E :=
  FiniteDimensional.right F K E

/-- Theorem 16.10.4 (2): if `E` is a finite extension of a field `F` and `K` is a subfield of
`E` containing `F`, then `K` is a finite extension of `F`. -/
theorem finiteDimensional_left_of_finite (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (K : IntermediateField F E) : FiniteDimensional F K :=
  FiniteDimensional.left F K E

/-- Theorem 16.10.4 (3): if `E` is a finite extension of a field `F` and `K` is a subfield of
`E` containing `F`, then `(E:F) = (E:K)(K:F)`, i.e.
`Module.finrank F E = Module.finrank K E * Module.finrank F K`. -/
theorem finrank_mul_finrank_of_finite (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (K : IntermediateField F E) :
    Module.finrank F E = Module.finrank K E * Module.finrank F K := by
  simpa only [Nat.mul_comm] using (Module.finrank_mul_finrank F K E).symm

end

end Ch16

-- Canonical mathlib owner of the tower law, reused above.
#check @Module.finrank_mul_finrank
