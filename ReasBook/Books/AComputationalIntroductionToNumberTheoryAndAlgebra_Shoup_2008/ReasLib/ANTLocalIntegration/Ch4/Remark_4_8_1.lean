/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_8_1_Encoding

/-!
# Remark 4.8.1 (source §4.6.2): the Chinese remainder theorem as an encoding of `a` as
`(a mod n 1, …, a mod n k)`

Source passage (Shoup, §4.6.2, opening remark on the Chinese remainder theorem):

> "One interpretation of the Chinese remainder theorem is that if we 'encode' an integer `a`, with
> `0 ≤ a < n`, as the sequence `(a 1, …, a k)`, where `a i = a mod n i` for `i = 1, …, k`, then we
> can efficiently recover `a` from this encoding. Here, of course, `n = n 1 ⋯ n k`, and the family
> `{n i}_{i = 1}^{k}` is pairwise relatively prime."

The reusable formal owner of the source's encoding map is `CRTWithErrors.ResidueEncoding`
(`Ch4/Remark_4_8_1_Encoding.lean`), which bundles the pairwise-coprime modulus family `n i` and the
canonical ring equivalence `ZMod (∏ i, n i) ≃+* Π i, ZMod (n i)` (`ZMod.prodEquivPi`). The source
sentence has two independent mathematical clauses, recorded here as atomic declarations:

* (1) `remark_4_8_1_crt_encoding_recoverable_injective` — the residue encoding is injective, so `a`
  is uniquely determined by its encoding;
* (2) `remark_4_8_1_crt_encoding_recoverable_unique_residue` — for `0 ≤ a < n` there is exactly one
  `b` in `[0, n)` with the same residues `b ≡ a (mod n i)`, the recoverability clause.

The source's "efficiently" is a cost statement and belongs to Remark 4.8.4's own item, so it is not
folded into this remark. Statements only; every proof body is `:= sorry`.
-/

public section

open scoped BigOperators

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι]

/-- Remark 4.8.1 (1): the source's encoding `a ↦ (a mod n 1, …, a mod n k)` over a pairwise-coprime
family `{n i}` is injective, so an integer `a` (in the source's range `0 ≤ a < n`) is uniquely
determined by its residue sequence. This is the formal content of the source's "we can … recover
`a` from this encoding" restricted to the residual ring `ZMod (∏ i, n i)`. -/
theorem remark_4_8_1_crt_encoding_recoverable_injective (E : ResidueEncoding ι) :
    Set.InjOn E.encode {a : ℕ | a < ∏ i, E.n i} :=
  sorry

/-- Remark 4.8.1 (2): recoverability of the message. For every integer `a` in the source's range
`0 ≤ a < n`, there is exactly one integer `b` in `[0, n)` satisfying `b ≡ a (mod n i)` for all `i`;
this `b` is the source's recovered `a`, and it is the representative carried by
`ResidueEncoding.crtResidue`. -/
theorem remark_4_8_1_crt_encoding_recoverable_unique_residue (E : ResidueEncoding ι) (a : ℕ)
    (ha : a < ∏ i, E.n i) :
    ∃! b : ℕ, b < ∏ i, E.n i ∧ ∀ i, b ≡ a [MOD E.n i] :=
  sorry

end CRTWithErrors

public section

/-! Canonical owners and tools cited by this remark, recorded for reuse:

* `ZMod.prodEquivPi` — the Chinese remainder ring equivalence
  `ZMod (∏ i, a i) ≃+* Π i, ZMod (a i)` for pairwise-coprime `a`, the encoding behind
  `ResidueEncoding.equiv`.
* `ZMod.prodEquivPi_apply` — its componentwise reading, the source's `a i = a mod n i`.
* `Nat.chineseRemainderOfFinset` — the integer CRT combination into `[0, ∏ i ∈ t, s i)`, the tool
  behind `ResidueEncoding.crtResidue`.
* `Nat.chineseRemainderOfFinset_lt_prod` — the `k < ∏ i ∈ t, s i` range bound of that combination.
* `CRTWithErrors.ResidueEncoding` and `CRTWithErrors.ResidueEncoding.ofModuli` — the item-owned
  encoding object and its `sorry`-free constructor from source data. -/

#check ZMod.prodEquivPi
#check ZMod.prodEquivPi_apply
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainderOfFinset_lt_prod
#check CRTWithErrors.ResidueEncoding
#check CRTWithErrors.ResidueEncoding.ofModuli
