/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.SquareRootsOneMod

/-!
# Exercise 2.10.3 (Shoup, Exercise 2.35): the square roots of `1` modulo `4`, `8`, and `16`

Source (Shoup, Exercise 2.35): "Calculate the square roots of `1` modulo `4`, `8`, and `16`."

The residue ring `Z_n` is `ZMod n`, and an integer congruence `x ^ 2 ≡ 1 (mod n)` is the
equality `x ^ 2 = 1` in `ZMod n`. The answers are the residue classes `[1]`, `[3]` modulo `4`;
`[1]`, `[3]`, `[5]`, `[7]` modulo `8`; and `[1]`, `[7]`, `[9]`, `[15]` modulo `16`. These are
recorded as the complete solution sets of `x ^ 2 = 1` in the shared number-theory owner
`ReasLib.NumberTheory.SquareRootsOneMod`.
-/

/-
Exercise 2.10.3: modulo `4`, the square roots of `1` in `ZMod 4` are exactly `[1]` and `[3]`.
-/
#check (ReasLib.NumberTheory.SquareRootsOneMod.sq_eq_one_mod_four :
  ∀ x : ZMod 4, x ^ 2 = 1 ↔ x = 1 ∨ x = 3)

/-
Exercise 2.10.3: modulo `8`, the square roots of `1` in `ZMod 8` are exactly `[1]`, `[3]`, `[5]`
and `[7]`.
-/
#check (ReasLib.NumberTheory.SquareRootsOneMod.sq_eq_one_mod_eight :
  ∀ x : ZMod 8, x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7)

/-
Exercise 2.10.3: modulo `16`, the square roots of `1` in `ZMod 16` are exactly `[1]`, `[7]`,
`[9]` and `[15]`.
-/
#check (ReasLib.NumberTheory.SquareRootsOneMod.sq_eq_one_mod_sixteen :
  ∀ x : ZMod 16, x ^ 2 = 1 ↔ x = 1 ∨ x = 7 ∨ x = 9 ∨ x = 15)
