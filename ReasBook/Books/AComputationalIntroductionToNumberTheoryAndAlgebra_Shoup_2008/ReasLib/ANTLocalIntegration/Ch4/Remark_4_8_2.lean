/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_8_2_Decodability

/-!
# Remark 4.8.2 (source §4.6.2, "Chinese remaindering with errors")

Alice encodes `a` as `(a 1, …, a k)` and sends this encoding to Bob over an imperfect network;
some (hopefully not too many) of the values may be corrupted. The question is whether Bob can still
efficiently recover `a` from its corrupted encoding.

## Translation

The source passage poses a question; it asserts no theorem. The formal owner is the `Prop`-valued
predicate `CRTWithErrors.ResidueEncoding.Decodable E ℓ b` in
`Ch4.Remark_4_8_2_Decodability.lean`: some message `a` is a nearest encoding of the received tuple
`b`, that is, `hammingDist (E.encode a) b ≤ ℓ`. The Definition 4.8.1 good/bad position sets are
related to this owner by `goodBadPositions_bad_card_le` and `decodable_iff_value`. The labeled
theorem below records only the positive example supported by the remark: an uncorrupted received
tuple, namely `E.encode a` itself, is decodable at every bound. The word "efficiently" is not
formalized, since the remark supplies no cost model and no decoding algorithm is introduced until
Algorithm 4.8.1.
-/

public section

namespace CRTWithErrors

universe u

variable {ι : Type u} [Fintype ι]

/-- Remark 4.8.2: the uncorrupted encoding `E.encode a` — the source's `(a 1, …, a k)` sent over a
perfect network — has the positive answer `E.Decodable ℓ (E.encode a)` to the source question for
every error bound `ℓ`; the recovered message is the original `a`. This is the corruption-free case
only; the remark asserts no general recovery guarantee. -/
theorem ResidueEncoding.decodable_encode (E : ResidueEncoding ι) (a ℓ : ℕ) :
    E.Decodable ℓ (E.encode a) :=
  sorry


/-- The recovery question concerns one message in the permitted range,
rather than the existence of some nearby residue tuple. -/
def ResidueEncoding.HasUniqueNearbyMessage (E : ResidueEncoding ι) (M ℓ : ℕ)
    (received : Π i, ZMod (E.n i)) : Prop :=
  ∃! a : ℕ, a ≤ M ∧ hammingDist (E.encode a) received ≤ ℓ

end CRTWithErrors

-- Canonical anchors for Remark 4.8.2.
open CRTWithErrors in
#check ResidueEncoding.Decodable
open CRTWithErrors in
#check ResidueEncoding.Decodable_iff
open CRTWithErrors in
#check ResidueEncoding.Decodable.mono
open CRTWithErrors in
#check ResidueEncoding.goodBadPositions_bad_card_le
open CRTWithErrors in
#check ResidueEncoding.decodable_iff_value
open CRTWithErrors in
#check ResidueEncoding.decodable_encode
end
