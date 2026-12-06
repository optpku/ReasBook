/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_10_2_Malleability
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2

/-!
# Exercise 4.10.2 (source Exercise 4.25, §4.7): the round-number bid-inflation attack

Source (Shoup, §4.7, Exercise 4.25). Alice submits a bid to an auction, encrypting it under the
auction service's RSA public key `(n, e)`; bids are encoded as the integers in `[0, n)` and Alice's
bid `m` is a "round number", i.e. `10 ∣ m`. Show how an eavesdropper, without knowing `m`, can
submit an encryption of a bid exceeding `m` by `10%`, and that the attack works however large the
space of possible bids is.

Formalization map. The encryption is the existing owner `Nat.rsaEncrypt e : ZMod N → ZMod N`,
`α ↦ α ^ e` (Algorithm 4.10.2), and the *eavesdropper's* operation is the public multiplication of
the observed ciphertext `β = rsaEncrypt e ↑m` by the public value `rsaEncrypt e 2 = [2 ^ e]_N`.
Multiplicativity of the ciphertext map (the sibling foundation owner `Nat.rsaEncrypt_mul`) makes
`β * rsaEncrypt e 2` a valid ciphertext of the plaintext `2*m`, so an inflated bid `2*m`, which
exceeds `m` by exactly `10%` (`2*m = m + m/10` for a round number `m`), is encrypted without the
eavesdropper ever learning `m` — the operation needs only the public data `β` and `e`. The bound
`2*m < N` records that the inflated bid is still a validly encoded bid; "even if the space of
possible bids is very large" is complexity prose and is deliberately not encoded.

Statements only: every proof body is `:= sorry`.
-/

public section

namespace Nat

/-- Multiplicativity of the raw modular power map. -/
theorem rsaMalleability_mul {N e : ℕ} (a b : ZMod N) :
    rsaEncrypt e a * rsaEncrypt e b = rsaEncrypt e (a * b) :=
  (rsaEncrypt_mul e a b).symm

/-- Raising a multiple of ten by one tenth multiplies its quotient by eleven. -/
theorem roundBid_exceeds {m : ℕ} (hm : 10 ∣ m) :
    m + m / 10 = 11 * (m / 10) := by
  sorry

/-- The underlying residue-ring identity for an exact one-tenth increase. -/
theorem roundBidRatio {N m : ℕ} (hm : 10 ∣ m) (h10 : Nat.Coprime 10 N)
    (hRange : m + m / 10 < N) :
    ∃ ratio : ZMod N, (10 : ZMod N) * ratio = 11 ∧
      (m : ZMod N) * ratio = ((m + m / 10 : ℕ) : ZMod N) := by
  sorry

end Nat

/-! Existing owners reused by this exercise: the RSA ciphertext map `Nat.rsaEncrypt`, its
multiplicativity `Nat.rsaEncrypt_mul` of the sibling foundation module, and the decryption exponent
`Nat.rsaDecryptionExponent` of Remark 4.10.2. -/

#check Nat.rsaEncrypt
#check Nat.rsaEncrypt_mul
#check Nat.rsaDecryptionExponent
