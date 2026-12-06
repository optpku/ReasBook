/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Example 16.1.2

"A computational introduction to number theory and algebra", §16.1 (*Algebras*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 440.



Mathlib already owns this construction: for a bundled subring `S : Subring E` of a commutative ring
`E`, the canonical instance `Subring.toAlgebra` (produced by `Algebra.ofSubring` specialized to
`Algebra.id E`) makes `E` an `S`-algebra whose structure map is the inclusion `S.subtype`.
The declarations below expose that structure map and the resulting scalar action, recovering the
source's phrase "via inclusion" without introducing a new algebra owner.
-/

@[expose] public section

namespace Algebra

/-- Example 16.1.2: if `S` is a subring of the commutative ring `E`, then `E` is an `S`-algebra
via inclusion, meaning its algebra structure map is the subring inclusion `S.subtype : S →+* E`. -/
theorem subringAlgebraMapOfSubring {E : Type u} [CommRing E] (S : Subring E) :
    algebraMap S E = Subring.subtype S :=
  sorry

/-- The algebra structure map of the inclusion algebra at `S` is the underlying inclusion
`Subtype.val : S → E`. -/
theorem subringAlgebraMap_coe {E : Type u} [CommRing E] (S : Subring E) (x : S) :
    algebraMap S E x = (x : E) :=
  sorry

/-- The scalar action of the inclusion algebra is multiplication in `E`: for `x : S` and
`y : E`, one has `x • y = (x : E) * y`, i.e. the source's `c α := τ(c) α` with `τ` the
inclusion. -/
theorem subringAlgebra_smul_def {E : Type u} [CommRing E] (S : Subring E)
    (x : S) (y : E) :
    x • y = (x : E) * y :=
  sorry

end Algebra
