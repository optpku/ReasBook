/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definition 2.5.1: integer scalar multiples of a residue class

For residue classes `α₁, …, α_k ∈ Z_n` the source writes their sum as `∑_{i = 1}^{k} αᵢ`, with the
convention that this sum is `[0]` when `k = 0`. In the special case where all the `αᵢ` have the
same value `α`, the source defines the integer scalar multiple `k · α` (written `kα` for short) by
iterated sums, `k · α := ∑_{i = 1}^{k} α`, with the conventions
`0 · α = [0]`, `1 · α = α`, `2 · α = α + α`, `3 · α = α + α + α`, and so on. The additive inverse
of `k · α` is `k · (-α)`, written `(-k) · α`, so that `(-1) · α = -α`,
`(-2) · α = (-α) + (-α) = -(α + α)`, and so on; hence `k · α` is defined for every integer `k`.
The source then records the dictionary `k[a] = [ka] = [k][a]` between integer scalar multiples of
the residue class `[a]` and products, and the scalar identities

`k(ℓα) = (kℓ)α = ℓ(kα)`, `(k + ℓ)α = kα + ℓα`, `k(α + β) = kα + kβ`,
`(kα)β = k(αβ) = α(kβ)`

for all `α, β ∈ Z_n` and `k, ℓ ∈ ℤ`.

Translations used below: the residue ring `Z_n` is `ZMod n`, and the source's `k · α` (and `kα`) is
the canonical `ℤ`-scalar action `k • α` of the ring structure of `ZMod n`, with the source's `[a]`
the integer class `(a : ZMod n)`. The source's own `k · α` notation is deliberately not
introduced: the canonical `•` operator already owns it. The ambient "`n` is a positive integer" of
Section 2.5 is a precondition of the residue-class construction rather than a hypothesis of these
identities, so no positivity side condition is carried here.

The identities of this passage are also formalized in `Ch2/Definition_2_5_2.lean`; the atomic
declarations below are named distinctly from that file's `ZMod.zsmul_*` family so that later stages
have a source-labeled surface for this item without duplicate declarations.
-/

public section

namespace ZMod

/-- Definition 2.5.1 (1): the source's iterated-sum definition `k · α := ∑_{i = 1}^{k} α` of a single
residue class `α ∈ Z_n`, read as the `Finset.range`-indexed sum of the constant family `α`,
`k • α = ∑ i ∈ Finset.range k, α`. -/
theorem zsmul_eq_range_sum {n : ℕ} (k : ℕ) (α : ZMod n) :
    k • α = ∑ i ∈ Finset.range k, α :=
  sorry

/-- Definition 2.5.1 (2): the source's convention `0 · α = [0]` for the empty sum of copies of `α`;
`(0 : ℤ) • α = 0` in the residue ring `ZMod n`. -/
theorem zero_zsmul_eq_zero {n : ℕ} (α : ZMod n) : (0 : ℤ) • α = 0 :=
  sorry

/-- Definition 2.5.1 (3): the source's additive-inverse clause for the scalar multiple, `k · (-α)` is
the additive inverse of `k · α` and equals `(-k) · α`, i.e. `k • (-α) = (-k) • α`. -/
theorem zsmul_neg_eq_neg_zsmul {n : ℕ} (k : ℤ) (α : ZMod n) : k • (-α) = (-k) • α :=
  sorry

/-- Definition 2.5.1 (4): the source's special case `(-1) · α = -α` of the inverse clause, i.e.
`(-1 : ℤ) • α = -α`. -/
theorem neg_one_zsmul_eq_neg {n : ℕ} (α : ZMod n) : (-1 : ℤ) • α = -α :=
  sorry

/-- Definition 2.5.1 (5): the source's dictionary `k[a] = [ka] = [k][a]` tying integer scalar
multiples of the residue class `[a]` to products, `k • (a : ZMod n) = (k * a : ZMod n)`. -/
theorem zsmul_intCast_eq_cast_mul {n : ℕ} (k a : ℤ) :
    k • ((a : ℤ) : ZMod n) = (((k : ℤ) : ZMod n) * ((a : ℤ) : ZMod n)) :=
  sorry

/-- Definition 2.5.1 (6): the source's dictionary `k[a] = [ka]` in the class of the product of the
integers, `k • (a : ZMod n) = ((k * a : ℤ) : ZMod n)`. -/
theorem zsmul_intCast_eq_intCast_mul {n : ℕ} (k a : ℤ) :
    k • ((a : ℤ) : ZMod n) = ((k * a : ℤ) : ZMod n) :=
  sorry

/-- Definition 2.5.1 (7): the source's scalar-identity chain `k(ℓα) = (kℓ)α`, i.e.
`k • (ℓ • α) = (k * ℓ) • α`. -/
theorem zsmul_zsmul_eq_mul {n : ℕ} (k ℓ : ℤ) (α : ZMod n) : k • (ℓ • α) = (k * ℓ) • α :=
  sorry

/-- Definition 2.5.1 (8): the source's scalar-identity chain `(kℓ)α = ℓ(kα)`, i.e.
`k • (ℓ • α) = ℓ • (k • α)`. -/
theorem zsmul_zsmul_eq_comm {n : ℕ} (k ℓ : ℤ) (α : ZMod n) : k • (ℓ • α) = ℓ • (k • α) :=
  sorry

/-- Definition 2.5.1 (9): the source's scalar identity `(k + ℓ)α = kα + ℓα`, i.e.
`(k + ℓ) • α = k • α + ℓ • α`. -/
theorem add_zsmul_eq_sum {n : ℕ} (k ℓ : ℤ) (α : ZMod n) : (k + ℓ) • α = k • α + ℓ • α :=
  sorry

/-- Definition 2.5.1 (10): the source's scalar identity `k(α + β) = kα + kβ`, i.e.
`k • (α + β) = k • α + k • β`. -/
theorem zsmul_add_eq_sum {n : ℕ} (k : ℤ) (α β : ZMod n) : k • (α + β) = k • α + k • β :=
  sorry

/-- Definition 2.5.1 (11): the source's product chain `(kα)β = k(αβ)`, i.e.
`(k • α) * β = k • (α * β)`. -/
theorem zsmul_mul_eq_self {n : ℕ} (k : ℤ) (α β : ZMod n) : (k • α) * β = k • (α * β) :=
  sorry

/-- Definition 2.5.1 (12): the source's product chain `(kα)β = α(kβ)`, i.e.
`(k • α) * β = α * (k • β)`. -/
theorem zsmul_mul_eq_mul_zsmul {n : ℕ} (k : ℤ) (α β : ZMod n) :
    (k • α) * β = α * (k • β) :=
  sorry

end ZMod

-- Definition 2.5.1: canonical mathlib owners underlying the source's scalar-multiple definition,
-- its inverse clause, the residue-class dictionary, and the four scalar identities.
#check @zsmul_eq_mul
#check @zsmul_eq_mul'
#check @nsmul_eq_mul
#check @smul_neg
#check @neg_smul
#check @neg_smul_neg
#check @Int.cast_mul
#check @mul_smul
#check @smul_comm
#check @add_smul
#check @smul_add
#check @zero_smul
#check @Finset.sum_const
#check @Finset.sum_const_zero

end
