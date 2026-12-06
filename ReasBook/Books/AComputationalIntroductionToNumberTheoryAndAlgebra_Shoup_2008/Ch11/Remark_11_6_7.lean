/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_7_ShortExponent
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_14

/-! The textbook compares two square-root terms in an illustrative parameter regime.
The stated bound is conditional on the small-prime part, with the polynomial length factor
supplied by the earlier general theorem. -/

@[expose] public section

namespace ShortExponent

open AntStatements.Ch11

theorem shortExponentRecoveryCost (p : ℕ) (hp : p.Prime) (hbits : p.size = 1024)
    (hpart : 2^80 ≤ sourceSmallPrimePowerPart p (2^80)) :
    Real.sqrt (2^80 : ℝ) +
        Real.sqrt ((2^160 : ℝ) / (sourceSmallPrimePowerPart p (2^80) : ℝ)) ≤
      2 * (2^40 : ℝ) :=
  DiscreteLog.searchCost_le_shortExponent p hpart

end ShortExponent
