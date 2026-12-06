/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Remark 16.7.3

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 452.



The remark is expository reader guidance. It asserts no proposition, defines no notion, and names
no specific coefficient ring, polynomial, or exercise. The checks below record the canonical
Mathlib polynomial operations in which such polynomial analogues would be formulated.
-/

public section
open Polynomial

/- Remark 16.7.3: the canonical polynomial operations illustrating the natural polynomial
analogues of Chapter 1 exercises over an arbitrary coefficient semiring: the constant embedding,
the indeterminate, evaluation, and degree. -/
#check (Polynomial.C : ∀ {R : Type} [Semiring R], R →+* Polynomial R)
#check (@Polynomial.X : ∀ {R : Type} [Semiring R], Polynomial R)
#check (@Polynomial.eval : ∀ {R : Type} [Semiring R], R → Polynomial R → R)
#check (@Polynomial.natDegree : ∀ {R : Type} [Semiring R], Polynomial R → ℕ)

end
