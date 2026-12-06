/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_8_1_Positions
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_8_1_Encoding

/-!
# `Decodable`: the question of §4.6.2 (Shoup Remark 4.8.2)

Alice encodes a message `a` as the residue tuple `a ↦ (a mod n 1, …, a mod n k)` over a
pairwise-coprime modulus family, sends it over an imperfect network, and some coordinates
(hopefully at most `ℓ` of them) are corrupted. Bob receives a tuple `b`; the question is whether the
original `a` can still be recovered from `b`.

## Translation

The faithful formal owner of that question is the `Prop`-valued predicate
`ResidueEncoding.Decodable E ℓ b`: some message `a` is a nearest encoding of the received tuple `b`,
that is, `hammingDist (E.encode a) b ≤ ℓ`. "Not too many" is the specified parameter `ℓ`, and
`hammingDist` counts the coordinates in which the residue tuples differ. The Definition 4.8.1
good/bad position sets are recovered by the bridges `goodBadPositions_bad_card_le` and
`decodable_iff_value`, the latter under the residue-representative condition
`∀ i, (b i).val < E.n i`. The product bound `P` of Definition 4.8.2 is a separate notion and is not
folded into this question. No decoder and no cost model are asserted. Statements only; every proof
body is `:= sorry`.
-/

public section

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Remark 4.8.2 (question owner): given the CRT encoding `E`, the specified error bound `ℓ`,
and the received tuple `b`, the original message can be recovered from `b` if some message `a` has
at most `ℓ` corrupted coordinates against `b`, that is, `hammingDist (E.encode a) b ≤ ℓ`. This
nearest-encoding condition is the source's `(a 1, …, a k)` differing from the received tuple in at
most `ℓ` of the `k` positions; it does not require equality off the corrupted set. It is a
`Prop`-valued question: no decoder, algorithm, or cost model is asserted. -/
def ResidueEncoding.Decodable (E : ResidueEncoding ι) (ℓ : ℕ) (b : Π i, ZMod (E.n i)) : Prop :=
  ∃ a : ℕ, hammingDist (E.encode a) b ≤ ℓ

/-- Spec for the question of Remark 4.8.2: `E.Decodable ℓ b` holds exactly when there is a
message `a` whose encoding differs from the received tuple `b` in at most `ℓ` coordinates. -/
theorem ResidueEncoding.Decodable_iff (E : ResidueEncoding ι) (ℓ : ℕ)
    (b : Π i, ZMod (E.n i)) :
    E.Decodable ℓ b ↔ ∃ a : ℕ, hammingDist (E.encode a) b ≤ ℓ :=
  sorry

/-- Remark 4.8.2: decodability against a received tuple is monotone in the error bound `ℓ`, so a
weaker requirement with a larger bound is also met. -/
theorem ResidueEncoding.Decodable.mono (E : ResidueEncoding ι) {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ')
    {b : Π i, ZMod (E.n i)} (hb : E.Decodable ℓ b) : E.Decodable ℓ' b :=
  sorry

/-- Bridge from the canonical `hammingDist` owner to Definition 4.8.1 and Assumption 4.8.1: when the
received tuple is given by realizable residue representatives `(b i).val < n i`, the value-wise bad
set of the two encodings `(E.encode a i)` and `(b i)` satisfies the bound `|B| ≤ ℓ` exactly when
`hammingDist (E.encode a) b ≤ ℓ`. The representative hypothesis is needed because `.val` equality
reflects equality in `ZMod (E.n i)` only for values below `E.n i`. -/
theorem ResidueEncoding.goodBadPositions_bad_card_le (E : ResidueEncoding ι) (a ℓ : ℕ)
    (b : Π i, ZMod (E.n i)) (hb : ∀ i, (b i).val < E.n i) :
    GoodBadPositions.IsWithinBadBound
        (GoodBadPositions.ofEncodings (fun i ↦ (E.encode a i).val) (fun i ↦ (b i).val)) ℓ ↔
      hammingDist (E.encode a) b ≤ ℓ :=
  sorry

/-- Remark 4.8.2 in the value presentation of Definition 4.8.1: for a received tuple of realizable
residue representatives, the nearest-encoding question `E.Decodable ℓ b` holds exactly when some
message `a` has a value-wise bad-position set satisfying `|B| ≤ ℓ`. -/
theorem ResidueEncoding.decodable_iff_value (E : ResidueEncoding ι) (ℓ : ℕ)
    (b : Π i, ZMod (E.n i)) (hb : ∀ i, (b i).val < E.n i) :
    E.Decodable ℓ b ↔
      ∃ a : ℕ, GoodBadPositions.IsWithinBadBound
        (GoodBadPositions.ofEncodings (fun i ↦ (E.encode a i).val) (fun i ↦ (b i).val)) ℓ :=
  sorry

end CRTWithErrors

end
