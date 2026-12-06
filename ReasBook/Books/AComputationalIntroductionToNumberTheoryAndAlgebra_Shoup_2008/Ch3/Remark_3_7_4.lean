/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Theorem_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Proposition_3_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Notation_3_4_2_QuoRem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# Remark 3.7.4: the special case `ℓ = 1` and the two high-order digits of `r`

Source §3.3.4 "Division with remainder". After the high-level division-with-remainder strategy and
its running-block invariant `0 ≤ r < B ^ (i + 1) * b`, the source singles out the special case
of a one-digit divisor (`ℓ = 1`):

> *"We shall first consider a special case; namely, the case where `ℓ = 1`. In this case, the
> computation of the quotient `⌊r / (B ^ i * b)⌋` is facilitated by the following theorem, which
> essentially tells us that this quotient is determined by the two high-order digits of `r`."*

The remark introduces no new object: it sets up the `ℓ = 1` case and forward-references the
printed Theorem 3.1, whose estimate `⌊x / y⌋ = ⌊x' / y'⌋` is already owned by
`Ch3.ediv_eq_ediv_highOrderDigit` (with the order-form companion
`Ch3.ediv_eq_ediv_highOrderDigit_bounds`), and whose quotient digit
`qᵢ = ⌊r / (B ^ i * b)⌋` is the `ℕ`-valued owner `Ch3.divRemQuotient` together with the
§3.3.4 invariant `Ch3.DivRemLoopInvariant`.

The `ℓ = 1` reading is made precise through the *block* `N := r / B ^ i`: its two base-`B`
digits are `N / B` (the digit at position `i + 1` of `r`) and `N % B` (the digit at position `i`,
the lower of the two high-order digits). The quotient digit computed from them is
`⌊r / (B ^ i * b)⌋ = ⌊(N / B * B + N % B) / b⌋`, the form in which the source reads it off
the top two digits of `r`.
The bridge `Ch3.remark_3_7_4_highOrderDigit_quotient` records this identity as one atomic
equality; the pointer lemma `Ch3.blockDigit_read_low` identifies the low digit `N % B` of the
block with the little-endian digit read `Int.baseBDigit B (r : ℤ) i` of `r`, and the `#check`
block below records the reused quotient API. Nothing of Theorem 3.1 or Proposition 3.7.1 is
re-declared.
-/

public section

namespace Ch3

-- Remark 3.7.4: the forward-referenced printed Theorem 3.1 — the floor-quotient estimate
-- `⌊x / y⌋ = ⌊x' / y'⌋` determined by the high-order parts and its order-form companion.
#check Ch3.ediv_eq_ediv_highOrderDigit
#check Ch3.ediv_eq_ediv_highOrderDigit_bounds

-- Remark 3.7.4: the quotient digit `qᵢ = ⌊r / (B ^ i * b)⌋` of the `ℓ = 1` case and the
-- §3.3.4 running-block invariant it is computed under.
#check Ch3.divRemQuotient
#check Ch3.DivRemLoopInvariant

-- Remark 3.7.4: the "two high-order digits of `r`" are read from the little-endian base-`B` digit
-- vector (mathlib's `Nat.digits`, the chapter's `Int.baseBDigits`); the pair operation
-- `(qᵢ, hi) ← QuoRem(tmp, b₀)` of the `ℓ = 1` algorithm is `Ch3.QuoRem`.
#check Nat.digits
#check Int.baseBDigits
#check Ch3.QuoRem

/-- Remark 3.7.4: the special case `ℓ = 1`. With base `B ≥ 2`, a nonzero one-digit divisor `b`
(`0 < b`, `b < B`), block index `i`, running remainder `r` and block value `N = r / B ^ i`, if
`r = N * B ^ i + s` with `s < B ^ i`, then the quotient digit `qᵢ = ⌊r / (B ^ i * b)⌋` is
determined by the two base-`B` digits `N / B` and `N % B` of the block `N`, i.e.
`qᵢ = ⌊(N / B * B + N % B) / b⌋`. This is the printed Theorem 3.1
(`Ch3.ediv_eq_ediv_highOrderDigit`) applied with digit count `ℓ = 1`; the equality proof is
deferred. -/
theorem remark_3_7_4_highOrderDigit_quotient (B b i r N s : ℕ)
    (hB : 1 < B) (hb : 0 < b) (hbB : b < B) (hN : N = r / B ^ i)
    (hr : r = N * B ^ i + s) (hs : s < B ^ i) :
    divRemQuotient B b i r = (N / B * B + N % B) / b :=
  sorry

/-- Ch3: the low base-`B` digit `N % B` of the block `N = r / B ^ i` is the little-endian digit
`aᵢ` of `r`, i.e. `Int.baseBDigit B (r : ℤ) i`, provided `r` is not `0` and the block index `i`
is a genuine digit position of `r`. This connects the block digit pair in
`Ch3.remark_3_7_4_highOrderDigit_quotient` to the chapter's digit read. -/
theorem blockDigit_read_low (B i r N : ℕ) (hB : 1 < B) (hr : 0 < r) (hi : i < Nat.log B r)
    (hN : N = r / B ^ i) :
    N % B = Int.baseBDigit B (r : ℤ) i :=
  sorry

/-- Ch3: the high base-`B` digit `N / B` of the block `N = r / B ^ i` is the little-endian digit
`a (i + 1)` of `r`, i.e. `Int.baseBDigit B (r : ℤ) (i + 1)`, provided `r` is not `0` and the block
index satisfies `i + 1 < Nat.log B r` (so position `i + 1` is a genuine digit of `r` below the top
one). This connects the block digit pair in `Ch3.remark_3_7_4_highOrderDigit_quotient` to the
chapter's digit read. -/
theorem blockDigit_read_high (B i r N : ℕ) (hB : 1 < B) (hr : 0 < r)
    (hN : N = r / B ^ i) (hblock : N < B ^ 2) :
    N / B = Int.baseBDigit B (r : ℤ) (i + 1) :=
  sorry

end Ch3

end
