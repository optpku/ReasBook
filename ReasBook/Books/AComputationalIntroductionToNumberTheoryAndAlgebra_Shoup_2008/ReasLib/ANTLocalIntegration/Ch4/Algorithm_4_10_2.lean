/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2
public import Mathlib.Data.ZMod.Basic

/-!
# Algorithm 4.10.2: RSA message transmission

Source (Shoup, §4.7 "The RSA cryptosystem"): after Bob publishes his public key `(n, e)`, Alice
sends a secret message to Bob. A message is encoded canonically as a number between `0` and
`n - 1`, i.e. an element `α` of `ZMod n`. To encrypt `α`, Alice computes `β := α ^ e` (by repeated
squaring); the encrypted message is `β`. When Bob receives `β`, he computes `γ := β ^ d`, where `d`
is the decryption exponent, and interprets `γ` as a message.

Formalized below: the two operational steps of the algorithm as the named maps
`Nat.rsaEncrypt e : ZMod N → ZMod N`, `α ↦ α ^ e`, and `Nat.rsaDecrypt d : ZMod N → ZMod N`,
`β ↦ β ^ d`, together with the source's correctness requirement that decryption undoes encryption
for the source's message interpretation, `Nat.rsaDecrypt_rsaEncrypt`. The decryption exponent `d` is
the existing owner `Nat.rsaDecryptionExponent` of Remark 4.10.2; the residue ring `Z_n` is
`ZMod n` with `n = p * q`.

The canonical bit-string encoding prose ("a number between `0` and `n - 1`", "a bit string of
length less than `len(n)`") is represented by the ambient type `ZMod n`, whose elements are
canonically in `[0, n)`. The repeated-squaring *efficiency* prose is implementation-scale context
rather than a Lean statement, and is recorded here as context only.
-/

public section

namespace Nat

/-- Algorithm 4.10.2 (1), encryption step: Alice encrypts a message `α : ZMod N` by computing
`β := α ^ e`, the source's computation `β := α ^ e` for the public exponent `e`. Parameterized by
the modulus as `ZMod N`; the RSA modulus `n = p * q` is supplied by the caller. -/
def rsaEncrypt {N : ℕ} (e : ℕ) (α : ZMod N) : ZMod N :=
  α ^ e

/-- Algorithm 4.10.2 (2), decryption step: Bob computes `γ := β ^ d` from the received ciphertext
`β : ZMod N` and the decryption exponent `d`, the source's computation `γ := β ^ d`. -/
def rsaDecrypt {N : ℕ} (d : ℕ) (β : ZMod N) : ZMod N :=
  β ^ d

/-- Companion for `Nat.rsaEncrypt`: the encryption map sends a message to its `e`-th power, so
downstream users can rewrite `rsaEncrypt e α` to the raw `ZMod` power `α ^ e` without unfolding
the definition. -/
theorem rsaEncrypt_apply {N : ℕ} (e : ℕ) (α : ZMod N) :
    rsaEncrypt e α = α ^ e :=
  sorry

/-- Companion for `Nat.rsaDecrypt`: the decryption map sends a ciphertext to its `d`-th power, so
downstream users can rewrite `rsaDecrypt d β` to the raw `ZMod` power `β ^ d` without unfolding
the definition. -/
theorem rsaDecrypt_apply {N : ℕ} (d : ℕ) (β : ZMod N) :
    rsaDecrypt d β = β ^ d :=
  sorry

/-- Algorithm 4.10.2 (3), correctness: Bob's computed `γ := β ^ d` is the message `α` that Alice
encrypted, i.e. decryption undoes encryption for the source's message interpretation: with
`d := Nat.rsaDecryptionExponent p q e hcop` the decryption exponent recovered from the factorization
`n = p * q`, we have `rsaDecrypt d (rsaEncrypt e α) = α` for every message `α : ZMod (p * q)`.
This restates the operational identity `(α ^ e) ^ d = α` of `Nat.rsa_decrypt_encrypt` through the
named operations of this algorithm. -/
theorem rsaDecrypt_rsaEncrypt {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : e.Coprime (p * q).totient) (α : ZMod (p * q)) :
    rsaDecrypt (rsaDecryptionExponent p q e hcop) (rsaEncrypt e α) = α :=
  sorry


/-- The two powers use the same binary repeated-squaring routine. -/
def rsaEncryptBySquaring {N : ℕ} (e : ℕ) (message : ZMod N) : ZMod N :=
  npowBinRec e message

def rsaDecryptBySquaring {N : ℕ} (d : ℕ) (ciphertext : ZMod N) : ZMod N :=
  npowBinRec d ciphertext

theorem rsa_binary_powers_eq {N : ℕ} (e d : ℕ) (message ciphertext : ZMod N) :
    rsaEncryptBySquaring e message = rsaEncrypt e message ∧
      rsaDecryptBySquaring d ciphertext = rsaDecrypt d ciphertext := by
  sorry

end Nat

/-! Key material and operations of this algorithm, recorded for reuse: the published public key
`Nat.rsaPublicKey (p * q) e`, the received private key `Nat.rsaPrivateKey (p * q) d` built from the
decryption exponent `Nat.rsaDecryptionExponent`, and the two operations `Nat.rsaEncrypt` /
`Nat.rsaDecrypt` introduced above. `ZMod.val_pow` owns the reduced-residue fact behind the
repeated-squaring step. -/

#check Nat.rsaPublicKey
#check Nat.rsaPrivateKey
#check Nat.rsaDecryptionExponent
#check Nat.rsaEncrypt
#check Nat.rsaDecrypt
#check ZMod.val_pow
