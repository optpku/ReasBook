/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_3_1_MulInverse

/-!
# Definition 2.3.1: modular inverses

For `a z n : ℤ` with `n > 0`, `z` is a multiplicative inverse of `a` modulo `n` when
`a * z ≡ 1 [ZMOD n]`. The criterion of Theorem 2.5 (i), the uniqueness of the inverse modulo `n`
from Theorem 2.5 (iii), the symmetry `z ↦ a`, and invariance under congruent `a` are recorded as
atomic statements over `Int.ModEq`, together with the `ZMod` bridge and the in-range inverse value.
-/

public section

open Int

/-- Definition 2.3.1 (1): for integers `a z n`, `z` is a multiplicative inverse of `a` modulo `n`
if and only if `a * z ≡ 1 [ZMOD n]`. -/
theorem isMulInverse_iff_def {a z n : ℤ} :
    Int.ModEq.IsMulInverse a z n ↔ a * z ≡ 1 [ZMOD n] :=
  sorry

/-- Definition 2.3.1 (2): for `n > 0`, `a` has a multiplicative inverse modulo `n` if and only if
`gcd (a, n) = 1` (Theorem 2.5 (i)). -/
theorem exists_isMulInverse_iff_gcd_eq_one {a : ℤ} {n : ℕ} (hn : 0 < n) :
    (∃ z : ℤ, Int.ModEq.IsMulInverse a z (n : ℤ)) ↔ Int.gcd a n = 1 :=
  sorry

/-- Definition 2.3.1 (3): for `n > 0`, the multiplicative inverse of `a` modulo `n`, if it exists,
is uniquely determined modulo `n` (Theorem 2.5 (iii)): two inverses `z` and `z'` satisfy
`z ≡ z' [ZMOD n]`. -/
theorem eq_of_isMulInverse {a z z' n : ℤ} (hn : 0 < n)
    (hz : Int.ModEq.IsMulInverse a z n) (hz' : Int.ModEq.IsMulInverse a z' n) :
    z ≡ z' [ZMOD n] :=
  sorry

/-- Definition 2.3.1 (4): if `z` is a multiplicative inverse of `a` modulo `n`, then `a` is a
multiplicative inverse of `z` modulo `n`. -/
theorem isMulInverse_symmetric {a z n : ℤ} (h : Int.ModEq.IsMulInverse a z n) :
    Int.ModEq.IsMulInverse z a n :=
  sorry

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 39.
 -/
theorem isMulInverse_congr_left_iff {a a' z n : ℤ} (ha : a ≡ a' [ZMOD n]) :
    Int.ModEq.IsMulInverse a z n ↔ Int.ModEq.IsMulInverse a' z n :=
  sorry

/-
Canonical anchors for the definition: the integer congruence relation, its divisibility
dictionary, the integer gcd, and the residue-ring cast dictionary.
-/
#check Int.ModEq
#check Int.modEq_iff_dvd
#check Int.gcd
#check (ZMod.intCast_eq_intCast_iff :
  ∀ (a b : ℤ) (c : ℕ), (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [ZMOD c])

end
