/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM

/-!
# Remark 16.18.3

"A computational introduction to number theory and algebra", §17 (*Polynomial arithmetic and
applications*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 483.



This remark states a methodological cost convention, not a proposition: polynomial algorithms
over a ring `R` are charged only for operations in the coefficient ring `R`, uniformly in any
particular representation of the elements of `R`. In Lean terms `R` is an opaque parameter `R`
with `[Ring R]`, and the polynomials live in the canonical carrier `Polynomial R`, whose
addition and multiplication act coefficientwise through `Polynomial.C` and the operations of
`R`. No concrete formula, operation list, or complexity bound is asserted here, so no new
carrier, cost datatype, or theorem is introduced.
-/

section

universe u

/- Remark 16.18.3: algorithms for polynomials over a ring `R` are measured by counting
operations in `R`, treating `R` as an abstract data type. -/
#check (fun (R : Type u) [Ring R] => Polynomial R)

end

public section
namespace ANTLocal.Ch16

/-- The actual number of coefficient operations charged by the ring-operation
machine in the polynomial-arithmetic model. -/
noncomputable def coefficientOperationCount {R : Type*} [CommRing R]
    (code : Computation.FieldRAM.Program) (input : Computation.FieldRAM.Input R)
    (fuel : ℕ) : ℕ :=
  (Computation.FieldRAM.run code input fuel).fieldOps

end ANTLocal.Ch16
end
