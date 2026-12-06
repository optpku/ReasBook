/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Remark 6 4 2: source-faithful local Statement stage. -/

@[expose] public section

namespace ANT.Ch6

theorem natural_quotient_map {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    Function.Surjective (QuotientAddGroup.mk' H) ∧ (QuotientAddGroup.mk' H).ker = H := by sorry

theorem natural_quotient_map_add {G : Type*} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    QuotientAddGroup.mk' H (a + b) = QuotientAddGroup.mk' H a + QuotientAddGroup.mk' H b := by sorry

end ANT.Ch6

end
