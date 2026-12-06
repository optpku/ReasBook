/-
Authors: Yankun Wang
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Assumption_3_2_1_Domain

/-!
# Assumption 3.2.1: the common input domain

Both functions have real values and their input carrier is either the nonnegative integers
or the nonnegative reals, as represented by `ChapterDomain`.
-/

namespace Asymptotics

public section

/-- The two real-valued functions use the same input carrier. -/
abbrev ChapterFunctionPair (d : ChapterDomain) := ChapterFunction d × ChapterFunction d

end

end Asymptotics
