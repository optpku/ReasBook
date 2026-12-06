/-
Authors: Yankun Wang
-/

module

import Mathlib.Algebra.Algebra.Pi

/-!
# Example 16.1.5 (source prose: Example 16.5)

If `I` is an arbitrary set and `E` is an `R`-algebra, then the set
`Map(I, E)` of all functions `f : I → E` is naturally an `R`-algebra, with
addition, multiplication, and scalar multiplication defined pointwise.

In Lean the function set `Map(I, E)` is the function type `I → E`, and the
pointwise algebra structure is the existing canonical mathlib instance
`Function.algebra` (equivalently `Pi.algebra`), with the underlying Pi
operations evaluated pointwise by `Pi.add_apply`, `Pi.mul_apply`,
`Pi.smul_apply`, and `Pi.algebraMap_apply`.
-/

variable {R : Type*} [CommSemiring R] {I : Type*} {E : Type*} [Semiring E] [Algebra R E]

/- Example 16.1.5: `Map(I, E) = I → E` is an `R`-algebra for any set `I`
and any `R`-algebra `E`, with pointwise addition, multiplication, scalar
multiplication, and unit map. -/
#check (Function.algebra (ι := I) (A := E) : Algebra R (I → E))
#check (Pi.add_apply : ∀ (f g : I → E) (i : I), (f + g) i = f i + g i)
#check (Pi.mul_apply : ∀ (f g : I → E) (i : I), (f * g) i = f i * g i)
#check (Pi.smul_apply : ∀ (r : R) (f : I → E) (i : I), (r • f) i = r • f i)
#check (Pi.algebraMap_apply (A := fun _ => E) :
  ∀ (r : R) (i : I), (algebraMap R (I → E) r) i = algebraMap R E r)
