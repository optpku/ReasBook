/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_17_1
@[expose] public section
namespace ANTLocal.Ch16
theorem Example_16_17_4_nonUFD : ¬ UniqueFactorizationMonoid (Zsqrtd (-3)) := by sorry
theorem Example_16_17_4_units (a : Zsqrtd (-3)) : IsUnit a ↔ a = 1 ∨ a = -1 := by sorry
theorem Example_16_17_4_two_factorizations :
    (4 : Zsqrtd (-3)) = 2 * 2 ∧
      (4 : Zsqrtd (-3)) = (1 + Zsqrtd.sqrtd) * (1 - Zsqrtd.sqrtd) ∧
      Irreducible (2 : Zsqrtd (-3)) ∧
      Irreducible (1 + Zsqrtd.sqrtd : Zsqrtd (-3)) ∧
      Irreducible (1 - Zsqrtd.sqrtd : Zsqrtd (-3)) ∧
      ¬ Associated (2 : Zsqrtd (-3)) (1 + Zsqrtd.sqrtd) ∧
      ¬ Associated (2 : Zsqrtd (-3)) (1 - Zsqrtd.sqrtd) := by sorry
end ANTLocal.Ch16
