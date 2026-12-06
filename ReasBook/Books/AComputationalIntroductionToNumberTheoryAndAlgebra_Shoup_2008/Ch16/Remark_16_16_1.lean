/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.CharP.IntegralDomain

/-!
# Remark 16.16.1

"A computational introduction to number theory and algebra", §16.9 (*Unique factorization
domains*):

> Throughout this section, `D` denotes an integral domain.

This remark introduces no assertion beyond fixing the ambient setting: `D` is a commutative ring
with `NoZeroDivisors`, i.e. an integral domain. In mathlib this is the ambient typeclass pair
`[CommRing D] [IsDomain D]`, the convention already used by the files of this chapter. The
canonical owners are recorded below; no new owner, data, or theorem is introduced.
-/

@[expose] public section


/- Remark 16.16.1: Throughout this section, the ambient setting for `D` is
`[CommRing D] [IsDomain D]` (integral domain). -/
universe u
#check (@CommRing : Type u → Type u)
#check (@IsDomain : (α : Type u) → [Semiring α] → Prop)

-- With `[CommRing D] [IsDomain D]`, `D` carries cancellation and has no zero divisors.
example {D : Type u} [CommRing D] [IsDomain D] : NoZeroDivisors D := inferInstance
example {D : Type u} [CommRing D] [IsDomain D] : IsCancelMulZero D := inferInstance

-- A downstream consequence of the ambient setting: the ring characteristic is zero or prime.
#check (@CharP.ringChar_eq_zero_or_prime :
  (R : Type u) → [CommRing R] → [IsDomain R] → (ringChar R = 0 ∨ (ringChar R).Prime))

end
