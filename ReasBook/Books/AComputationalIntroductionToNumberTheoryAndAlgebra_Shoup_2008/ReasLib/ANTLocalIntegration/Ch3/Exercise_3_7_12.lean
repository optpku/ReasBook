/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Int.Bitwise
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_12_WordOps

/-!
# Exercise 3.7.12: C/Java integer division/modulo versus the chapter convention

The source exercise (book label `Exercise 3.22`) is a C/Java-programmer observation: evaluate the
expressions `(-17) % 4`, `(-17) & 3`, `(-17) / 4`, and `(-17) >> 2`, and compare them with the
mathematical `(-17) mod 4` and `⌊-17/4⌋`, then explain.

The explanation is the coexistence of two rounding conventions on `ℤ`:

* C/Java truncate division (the `/` and `%` operators) uses *T-rounding*, i.e. the quotient is
  rounded toward zero and the remainder carries the sign of the dividend: `(-17) / 4 = -4` and
  `(-17) % 4 = -1`. Mathlib's canonical owners are `Int.tdiv` and `Int.tmod`.
* The chapter's `/` and `mod` use *F-rounding* (floor division): `⌊-17/4⌋ = -5` and
  `(-17) mod 4 = 3`. Mathlib's canonical owners are `Int.ediv` (the Lean operator `x / y`, equal to
  `Int.fdiv`) and `Int.emod` (the Lean operator `x % y`); the chapter's pair is `Ch3.QuoRem`.
* The bitwise forms are read through the word owners of `Ch3.Exercise_3_7_12_WordOps`:
  `Ch3.SignedShift.bandWord 32 (-17) 3` is a genuine 32-bit sign-extended AND of `-17` with the
  mask `3`, and its width parameter is used by the definition; `(-17) >> 2` is read through the
  word owner `Ch3.SignedShift.sarWord 32 (-17) 2`, which is the arithmetic shift
  `Int.shiftRight (-17) 2` (its width parameter is inert and not needed for the evaluation).
  The AND keeps the low two bits of the word, giving the nonnegative residue `(-17) mod 4 = 3`,
  which is the floor remainder, not the truncating remainder `(-17) % 4 = -1`; the shift
  sign-extends, giving the floor quotient `⌊-17/4⌋ = -5`. The general bridge
  `Ch3.SignedShift.bandWord_lowMask_eq_emod` reads the mask as `Ch3.SignedShift.lowMask 2 = 3`,
  and `Ch3.SignedShift.sarWord_eq_fdiv` identifies the shift with `Int.fdiv`.

The labeled `Ch3` declarations recover the source's concrete evaluations and comparisons, and the
word-level and floor-division bridge lemmas explain the findings.
-/

public section

namespace Ch3

/-- Exercise 3.7.12 (1): the C/Java quotient `(-17) / 4` is `-4`, the truncating quotient
`Int.tdiv (-17) 4` (rounding toward zero). -/
theorem exercise_3_7_12_java_div : Int.tdiv (-17) 4 = -4 :=
  sorry

/-- Exercise 3.7.12 (2): the C/Java remainder `(-17) % 4` is `-1`, the truncating remainder
`Int.tmod (-17) 4` (carrying the sign of the dividend). -/
theorem exercise_3_7_12_java_mod : Int.tmod (-17) 4 = -1 :=
  sorry

/-- Exercise 3.7.12 (3): the C/Java expression `(-17) & 3` is `3`: the bitwise AND of the
sign-extended 32-bit words of `-17` and of the literal mask operand `3`, namely
`Ch3.SignedShift.bandWord 32 (-17) 3`. This is the instance `k = 2` of
`bandWord_lowMask_eq_emod` with `lowMask 2 = 3`. -/
theorem exercise_3_7_12_java_and :
    Ch3.SignedShift.bandWord 32 (-17) 3 = 3 :=
  sorry

/-- Exercise 3.7.12 (4): the C/Java expression `(-17) >> 2` is `-5`, read through the word-level
arithmetic shift owner `Ch3.SignedShift.sarWord 32 (-17) 2`, whose definition is
`Int.shiftRight (-17) 2`; the width parameter is inert and not needed for the evaluation. -/
theorem exercise_3_7_12_java_shr :
    Ch3.SignedShift.sarWord 32 (-17) 2 = -5 :=
  sorry

/-- Exercise 3.7.12 (5): the chapter's floor remainder `(-17) mod 4` is `3`, Lean's `(-17 : ℤ) % 4`
(`Int.emod`). -/
theorem exercise_3_7_12_floor_mod : (-17 : ℤ) % 4 = 3 :=
  sorry

/-- Exercise 3.7.12 (6): the chapter's floor quotient `⌊-17/4⌋` is `-5`, Lean's `Int.fdiv (-17) 4`
(equivalently `Int.ediv (-17) 4`). -/
theorem exercise_3_7_12_floor_div : Int.fdiv (-17) 4 = -5 :=
  sorry

/-- Exercise 3.7.12 (7): the truncating and floor remainder conventions disagree on the negative
dividend: `Int.tmod (-17) 4 ≠ (-17 : ℤ) % 4`. -/
theorem exercise_3_7_12_mod_convention_differs :
    Int.tmod (-17) 4 ≠ (-17 : ℤ) % 4 :=
  sorry

/-- Exercise 3.7.12 (8): the truncating and floor quotient conventions disagree on the negative
dividend: `Int.tdiv (-17) 4 ≠ Int.fdiv (-17) 4`. -/
theorem exercise_3_7_12_div_convention_differs :
    Int.tdiv (-17) 4 ≠ Int.fdiv (-17) 4 :=
  sorry

/-- Exercise 3.7.12 (9): the C/Java bitwise AND keeps the nonnegative residue and therefore
disagrees with the truncating C/Java remainder on a negative dividend:
`(-17) & 3 = 3` while `Int.tmod (-17) 4 = -1`. It agrees with the floor remainder `(-17) mod 4`
because the mask `3 = 2 ^ 2 - 1` selects the low two bits. -/
theorem exercise_3_7_12_remainder_bitwise_ne_tmod :
    Ch3.SignedShift.bandWord 32 (-17) 3 ≠ Int.tmod (-17) 4 :=
  sorry

/-- Exercise 3.7.12 (9) companion: the C/Java bitwise AND with the low two bits does agree with
the chapter's floor remainder, `(-17) & 3 = (-17) mod 4 = 3`. -/
theorem exercise_3_7_12_remainder_bitwise_eq_floor :
    Ch3.SignedShift.bandWord 32 (-17) 3 = (-17 : ℤ) % 4 :=
  sorry

/-- Exercise 3.7.12 (10): the arithmetic shift `(-17) >> 2`, namely
`Ch3.SignedShift.sarWord 32 (-17) 2` (definitionally `Int.shiftRight (-17) 2`, with inert width
parameter), is `-5`, matching the floor quotient `⌊-17/4⌋ = Int.fdiv (-17) 4`; this is the
instance `x = -17`, `k = 2` of the general bridge `Ch3.SignedShift.sarWord_eq_fdiv`. -/
theorem exercise_3_7_12_shr_eq_fdiv :
    Ch3.SignedShift.sarWord 32 (-17) 2 = Int.fdiv (-17) 4 :=
  sorry

-- Canonical Lean anchors for this item: the two conventions on `ℤ` (truncating
-- `Int.tdiv`/`Int.tmod` versus floor `Int.ediv`/`Int.emod`/`Int.fdiv`), the two's-complement
-- bitwise owners `Int.land`/`Int.shiftRight` with the bit characterization `Int.testBit_land` and
-- the floor-division identity `Int.shiftRight_eq_div_pow`, the T-rounding division identity
-- `Int.mul_tdiv_add_tmod`, the relation between the two remainders `Int.emod_eq_tmod`, the
-- word-level bridges `Ch3.SignedShift.sarWord_eq_fdiv`, `Ch3.SignedShift.sarWord_eq_ediv` and
-- `Ch3.SignedShift.bandWord_lowMask_eq_emod`, and the chapter's floor pair `Ch3.QuoRem`.
#check Int.tdiv
#check Int.tmod
#check Int.ediv
#check Int.emod
#check Int.fdiv
#check Int.mul_tdiv_add_tmod
#check Int.emod_eq_tmod
#check Int.land
#check Int.testBit_land
#check Int.shiftRight
#check Int.shiftRight_eq_div_pow
#check Ch3.SignedShift.signBits
#check Ch3.SignedShift.sarWord
#check Ch3.SignedShift.bandWord
#check Ch3.SignedShift.lowMask
#check Ch3.SignedShift.sarWord_eq_fdiv
#check Ch3.SignedShift.sarWord_eq_ediv
#check Ch3.SignedShift.bandWord_lowMask_eq_emod
#check Ch3.QuoRem
#check Ch3.QuoRem_spec

end Ch3

end
