/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_3_Carmichael
public import Mathlib.Data.Set.Finite.Basic

/-!
# Remark 10.1.6 (source §10.2): Carmichael numbers are rare but infinite

Source (Shoup, §10.2, Remark 10.1.6): Carmichael numbers (Definition 10.1.3,
`Ch10.IsCarmichael`) are extremely rare, but it is known that there are infinitely many of them,
so they cannot be ignored; the following theorem (Theorem 10.2) puts some constraints on them.

The phrase "extremely rare" has no precise source quantifier and is recorded only as commentary;
the mathematical assertion re-exported here is the infinitude of the Carmichael numbers,
established by Alford–Granville–Pomerance and cited rather than proved in the source. The cross
reference to Theorem 10.2 is commentary; its content is owned by `Ch10/Theorem_10_1_2.lean`.

Statements only; the deferred proof body is exactly `:= sorry`.
-/

public section

namespace Ch10

-- Remark 10.1.6: the Carmichael-number notion named in the remark is
-- `Ch10.IsCarmichael` (Definition 10.1.3), a predicate on `ℕ`; the source's smallest
-- example `561 = 3 · 11 · 17` is the datum `Ch10.isCarmichael_561`.
#check Ch10.IsCarmichael
#check Ch10.isCarmichael_561

/-- Remark 10.1.6. There are infinitely many Carmichael numbers: the set
`{n : ℕ | Ch10.IsCarmichael n}` is infinite (Alford–Granville–Pomerance, cited, not proved in the
source). The source's "extremely rare" is qualitative and is not formalized. -/
theorem infinite_setOf_isCarmichael : Set.Infinite {n : ℕ | Ch10.IsCarmichael n} := sorry

end Ch10
