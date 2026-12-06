/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_10_BitString

/-!
# Example 6.1.10: the group of `n`-bit strings under exclusive or

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 146.



Translation dictionary: an `n`-bit string is `Ch6.BitString n := Fin n → ZMod 2` (from
`Ch6.Example_6_1_10_BitString`), exclusive or is the pointwise addition, the all-zero string is
`0`, and the inverse is negation, which is the identity on strings over `ZMod 2`. The group
structure is mathlib's canonical `Pi.addCommGroup` over `ZMod 2`. The formal statements quantify
over arbitrary `n : ℕ`; they are uniform in `n` and cover the source's positive-`n` case.
-/

public section

namespace Ch6

/-- Example 6.1.10 (1): for every positive integer `n`, the set of `n`-bit strings under exclusive
or forms an abelian group. The group law is the canonical `AddCommGroup (BitString n)` instance
`Ch6.bitStringAddCommGroup`, with addition the pointwise exclusive or. The hypothesis
`h_n_pos : 0 < n` records the source's positivity condition, which the available structure does
not otherwise need; every `AddCommGroup (BitString n)` fact is supplied by
`Ch6.bitStringAddCommGroup`. -/
theorem bitString_positive_abelianGroup (n : ℕ) (h_n_pos : 0 < n) :
    Nonempty (AddCommGroup (BitString n)) :=
  ⟨bitStringAddCommGroup n⟩

/-- Example 6.1.10 (2): in the group of `n`-bit strings under exclusive or, the "all zero" bit
string is a right identity, `a + 0 = a`. -/
theorem bitString_allZero_identity (n : ℕ) (a : BitString n) :
    a + 0 = a :=
  sorry

/-- Example 6.1.10 (2): the all-zero bit string also acts as a left identity under exclusive or,
`0 + a = a`. -/
theorem bitString_allZero_identity' (n : ℕ) (a : BitString n) :
    0 + a = a :=
  sorry

/-- The all-zero bit string is literally the constant-zero string, at every bit position of
`BitString n`; this is the identity element of the exclusive-or group. -/
theorem bitString_allZero_apply (n : ℕ) (i : Fin n) :
    (0 : BitString n) i = 0 :=
  bitString_zero_apply n i

/-- Example 6.1.10 (3): every `n`-bit string is its own inverse under exclusive or, `-a = a`. -/
theorem bitString_isOwnInverse (n : ℕ) (a : BitString n) :
    -a = a :=
  bitString_neg n a

end Ch6

end
