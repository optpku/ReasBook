/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.PowerOfTwo

/-!
# Remark 3.4.1: the base `B` is taken to be a constant power of 2

The source's remark is a modelling convention, not a mathematical assertion. It records the
choice, made for the rest of §3.3's roughly-pencil integer-arithmetic algorithms, to regard the
base `B` of the representation of an integer `a` as *fixed* (a constant, not a variable of the
algorithms) and, moreover, to take `B` to be a *power of two*. The stated reason is convenience:
"The choice of `B` as a power of 2 is convenient for a number of technical reasons."

Nothing here asserts a proposition. "`B` is a constant" is a verbal modelling decision with no
Lean content, and "`B` is a power of 2" is the attribute of the section's base parameter,
`Ch3.IsPowerOfTwoBase B`, i.e. `∃ k : ℕ, B = 2 ^ k`. The reusable owner of that convention lives
in `ReasLib.NumberTheory.PowerOfTwo`; the checks below record it together with the ambient
chapter and mathlib anchors for the same notion. A later item may simply *assume* this attribute,
rather than prove it here: the chapter's base-`B` digit surface does not even require it, since
`Ch3.Exercise_3_7_23` formalizes base-`B` digit vectors through `Nat.ofDigits B (Nat.digits B n)`
with only an unconstrained `B : ℕ` and the side condition `2 ≤ B`.

The canonical mathlib notion behind "`B` is a power of 2" is the 2-adic decomposition: every
nonzero `n` factors as `2 ^ k * m` with `m` odd, whose `m = 1` case is exactly a power of two.
-/

public section

namespace Ch3

/-
Remark 3.4.1: the source-facing entry for the modelling convention. The convention itself asserts
no proposition; it names the power-of-two attribute of the base parameter `B`, whose reusable owner
is `Ch3.IsPowerOfTwoBase` in `ReasLib.NumberTheory.PowerOfTwo`.
-/
#check Ch3.IsPowerOfTwoBase

-- Remark 3.4.1: canonical mathlib anchor for the base power-of-two convention — the 2-adic
-- decomposition to which the source's "B is a power of 2" refers.
#check Nat.exists_eq_two_pow_mul_odd

end Ch3

end
