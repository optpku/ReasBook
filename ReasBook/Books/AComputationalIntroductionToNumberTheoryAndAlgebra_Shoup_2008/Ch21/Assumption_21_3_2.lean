/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup

/-!
# Assumption 21.3.2: the order bound `(A4)`

Shoup, Chapter 21, "21.2.2 Correctness", records as assumption `(A4)` that the multiplicative order
of the residue class `[n]_r` in the unit group `(Z/rZ)^*` is greater than `4·len(n)^2`. The standing
context `(A0)`, in particular `gcd(n, r) = 1`, is owned by the structure `AKS.AKSSetup`, which
realises `[n]_r` as the unit `ZMod.unitOfCoprime S.n S.h_coprime` and `len(n)` as `Nat.size S.n`.
The predicate `AKSSetup.OrderGt` is the canonical owner of `(A4)`; this file records the
source-facing bridge to its explicit order inequality.
-/

public section

open AKS

namespace AKSSetup

/-- Assumption 21.3.2: `(A4)` the multiplicative order of the residue
`[n]_r = ZMod.unitOfCoprime S.n S.h_coprime ∈ (ZMod S.r)ˣ` is greater than
`4 * (Nat.size S.n) ^ 2`, where `Nat.size S.n = len(n)`. -/
theorem orderGt_iff_orderOf_gt (S : AKSSetup) :
    S.OrderGt ↔ 4 * (Nat.size S.n) ^ 2 < orderOf (ZMod.unitOfCoprime S.n S.h_coprime) :=
  sorry

/-- Introduction form of `(A4)`: an explicit bound on the multiplicative order of `[n]_r` yields
`S.OrderGt`. -/
theorem orderGt_of_orderOf_gt (S : AKSSetup)
    (h : 4 * (Nat.size S.n) ^ 2 < orderOf (ZMod.unitOfCoprime S.n S.h_coprime)) :
    S.OrderGt :=
  sorry

end AKSSetup

end
