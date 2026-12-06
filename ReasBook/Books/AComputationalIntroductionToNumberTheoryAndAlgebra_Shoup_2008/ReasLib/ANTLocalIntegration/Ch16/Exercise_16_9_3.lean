/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_8_4
public import Mathlib.FieldTheory.Minpoly.Field
@[expose] public section
namespace ANTLocal.Ch16.FourBit
open Polynomial
theorem Exercise_16_9_3_minpoly_1011 :
    minpoly (ZMod 2) (xi ^ 3 + xi + 1) = X ^ 2 + X + 1 := by sorry
end ANTLocal.Ch16.FourBit
