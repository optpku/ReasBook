/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup

/-!
# Assumption 21.3.3: the length bound `(A5)`

Shoup, Chapter 21, "21.2.2 Correctness", records as assumption `(A5)` that
`ℓ > 2·len(n)·⌊r^(1/2)⌋`. The standing context `(A0)` is owned by the structure
`AKS.AKSSetup`, in which `len(n)` is `Nat.size S.n` and `⌊r^(1/2)⌋` is the floor
square root `Nat.sqrt S.r`. The predicate `AKSSetup.LengthGt` (defined in this setup module) is the
canonical owner of `(A5)`; this file records the source-facing bridge to its explicit inequality.
-/

public section

open AKS

namespace AKSSetup

/-- Assumption 21.3.3 (1): `(A5)` the inequality
`2 * (Nat.size S.n) * (Nat.sqrt S.r) < S.ell`, where `Nat.size S.n = len(n)` and
`Nat.sqrt S.r = ⌊r^(1/2)⌋`. This restates the unfolding of `AKSSetup.LengthGt` in source form. -/
theorem lengthGt_iff (S : AKSSetup) :
    S.LengthGt ↔ 2 * Nat.size S.n * Nat.sqrt S.r < S.ell :=
  lengthGt_spec S

/-- Assumption 21.3.3 (2): the introduction form of `(A5)`; the explicit inequality
`2 * (Nat.size S.n) * (Nat.sqrt S.r) < S.ell` yields `S.LengthGt`. -/
theorem lengthGt_of_lt (S : AKSSetup)
    (h : 2 * Nat.size S.n * Nat.sqrt S.r < S.ell) :
    S.LengthGt :=
  (lengthGt_spec S).mpr h

end AKSSetup

end
