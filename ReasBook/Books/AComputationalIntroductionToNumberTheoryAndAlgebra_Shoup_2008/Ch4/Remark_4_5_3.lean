/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Congruence.Eea1009

/-!
# Remark 4.5.3: the threshold step of the `p = 1009` two-squares run

Source passage (Shoup, §4.5, closing the worked computation of Example 4.4):

> "The first `rj` that falls below the threshold `r* = ⌊√1009⌋ + 1 = 32` is at `j = 4`, and so
> we set `r := 28` and `t := -15`. One verifies that `r² + t² = 28² + 15² = 1009 = p`."

The table, the threshold equality, the row data, the Bézout identity, the congruence, and the two
source clauses are owned by `ReasLib.NumberTheory.Congruence.Eea1009`. This file records the two
source clauses as typed checks against that owner.
-/

/-
Remark 4.5.3 (1)
-/
#check (Int.crossingClause1009 :
  Int.reconstructionTable1009.crossingIndex ((Nat.sqrt 1009 : ℤ) + 1) 4)

/-
Remark 4.5.3 (2)
-/
#check (Int.sumSquaresClause1009 :
  (Int.reconstructionTable1009.r 4) ^ 2 + (Int.reconstructionTable1009.t 4) ^ 2 = 1009)

#check (Int.threshold1009 : Nat.sqrt 1009 + 1 = 32)
#check (Int.eeaRow1009 :
  (Int.reconstructionTable1009.r 4, Int.reconstructionTable1009.s 4,
    Int.reconstructionTable1009.t 4) = (28, 7, -15))
#check (Int.eeaBezoutRow1009 :
  Int.reconstructionTable1009.r 4 = 1009 * Int.reconstructionTable1009.s 4 +
    469 * Int.reconstructionTable1009.t 4)
#check (Int.eeaCongruence1009 :
  Int.ModEq 1009 (Int.reconstructionTable1009.r 4) (469 * Int.reconstructionTable1009.t 4))
#check (Int.sumSquaresClause1009_nat : 28 ^ 2 + 15 ^ 2 = 1009)
