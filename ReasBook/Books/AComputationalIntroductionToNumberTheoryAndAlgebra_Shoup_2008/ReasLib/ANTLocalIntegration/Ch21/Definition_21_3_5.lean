/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_6_AKS

/-!
# Definition 21.3.5: the letter `s`

In the correctness stage of the AKS test, the letter `s` is the multiplicative order of the residue
class `[p]_r` in the unit group `(ZMod r)ˣ`, the unit being `AKSSetup.pUnit`. The value of `s` and
the unit `pUnit` are owned by `Ch21.Definition_21_3_6_AKS`; this file records the source-facing
identification of `s` with the order of the underlying `ZMod.unitOfCoprime` element.
-/

public section

open AKS

namespace AKSSetup

/-- Definition 21.3.5 (1): `s` is the multiplicative order of `[p]_r ∈ Z_r^*`, i.e.
`s = orderOf (AKSSetup.pUnit S)`. -/
theorem s_eq_orderOf_pUnit (S : AKSSetup) : S.s = orderOf S.pUnit :=
  sorry

/-- Definition 21.3.5 (2): `s` is the multiplicative order of the concrete residue
`[p]_r = ZMod.unitOfCoprime S.p ⋯ ∈ (ZMod S.r)ˣ`, where `p ∣ n` and `gcd(n, r) = 1`. -/
theorem s_eq_orderOf_unitOfCoprime (S : AKSSetup) :
    S.s = orderOf (ZMod.unitOfCoprime S.p (S.h_coprime.coprime_dvd_left S.h_dvd)) :=
  sorry

end AKSSetup

end
