/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_8_4
public import Mathlib.FieldTheory.Minpoly.Field
@[expose] public section
namespace ANTLocal.Ch16.FourBit
theorem degree_two_elements (a : F16) :
    (minpoly (ZMod 2) a).natDegree = 2 ↔
      a = xi ^ 3 + xi ∨ a = xi ^ 3 + xi + 1 := by sorry
end ANTLocal.Ch16.FourBit
