/-
Authors: Yankun Wang
-/

module

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-
Exercise 16.4.2: every ring is a `ℤ`-algebra in a unique way; subrings are
`ℤ`-subalgebras; ring homomorphisms are `ℤ`-algebra homomorphisms. The canonical
mathlib owners of the three clauses are `Ring.toIntAlgebra` together with the
uniqueness statement `int_algebra_subsingleton`, the conversion
`subalgebraOfSubring` with its membership specification `mem_subalgebraOfSubring`,
and the conversion `RingHom.toIntAlgHom` with `RingHom.toIntAlgHom_apply` and
`RingHom.toIntAlgHom_injective`.
-/
#check (Ring.toIntAlgebra : (R : Type) → [Ring R] → Algebra ℤ R)
#check (int_algebra_subsingleton : ∀ {R : Type} [Ring R], Subsingleton (Algebra ℤ R))
#check (subalgebraOfSubring : ∀ {R : Type} [Ring R], Subring R → Subalgebra ℤ R)
#check (mem_subalgebraOfSubring : ∀ {R : Type} [Ring R] {x : R} {T : Subring R},
  (x ∈ subalgebraOfSubring T) ↔ x ∈ T)
#check (RingHom.toIntAlgHom : ∀ {R S : Type} [Ring R] [Ring S], (R →+* S) → R →ₐ[ℤ] S)
#check (RingHom.toIntAlgHom_apply : ∀ {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R),
  f.toIntAlgHom x = f x)
#check (RingHom.toIntAlgHom_injective : ∀ {R S : Type} [Ring R] [Ring S],
  ∀ a b : R →+* S, a.toIntAlgHom = b.toIntAlgHom → a = b)
