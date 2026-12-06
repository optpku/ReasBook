/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.BitComplement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Exercise 2.2.7: the `e`-bit complement and 2's-complement negation

Let `e` be a positive integer and let `a ∈ {0, …, 2 ^ e - 1}`. Write `ã` for the integer
obtained by inverting the bits in the `e`-bit binary representation of `a`, so that again
`ã ∈ {0, …, 2 ^ e - 1}`. The source shows that `ã + 1 ≡ -a [MOD 2 ^ e]`, which is the usual
rule for computing negatives in 2's-complement arithmetic.

The concrete datum `ã` is the arithmetic `e`-bit complement `Nat.compl e a := 2 ^ e - 1 - a`
(a standalone `def`, not a placeholder), which is exactly "invert the `e` bits of `a`". The range
restriction of the source becomes the explicit hypothesis `a < 2 ^ e`; the congruence lives in the
canonical owner `Int.ModEq` over `ℤ`, since `-a` has no ℕ-level image. The reusable mathematics of
this item is owned by `ReasLib.NumberTheory.BitComplement`.

(Printed in the source as "EXERCISE 2.9"; the pipeline label is `Exercise 2.2.7`.)
-/

public section

-- Canonical congruence owners underlying the rearrangement of `ã + 1 ≡ -a [ZMOD 2 ^ e]`.
#check Int.ModEq.neg
#check Int.ModEq.add
#check Int.modEq_iff_dvd
#check Int.natCast_modEq_iff

-- Residue-ring dictionary: `Int.ModEq` is equality of the induced `ZMod` classes.
#check ZMod.intCast_eq_intCast_iff
#check ZMod.natCast_eq_natCast_iff

-- The source datum and its arithmetic companions.
#check Nat.compl
#check Nat.compl_lt
#check Nat.add_compl
#check Nat.compl_compl

/- Exercise 2.2.7 -/
#check (Int.ModEq.compl_add_one :
  ∀ {e a : ℕ}, 0 < e → a < 2 ^ e → ((Nat.compl e a : ℤ) + 1) ≡ -(a : ℤ) [ZMOD 2 ^ e])
#check (Int.ModEq.compl_add_one_nat :
  ∀ {e a : ℕ}, 0 < e → a < 2 ^ e → Nat.compl e a + 1 ≡ 2 ^ e - a [MOD 2 ^ e])

-- The rule at a concrete numeral: `e = 4`, `a = 0` gives `ã = 15` and
-- `15 + 1 = 16 ≡ 0 = -0 (mod 16)`.
example : ((Nat.compl 4 0 : ℤ) + 1) ≡ -(0 : ℤ) [ZMOD 2 ^ 4] := by decide

-- And `e = 4`, `a = 3` gives `ã = 12` and `13 ≡ -3 (mod 16)`.
example : ((Nat.compl 4 3 : ℤ) + 1) ≡ -(3 : ℤ) [ZMOD 2 ^ 4] := by decide
