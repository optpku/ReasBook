/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Algorithm 4.10.1: RSA key generation

Source (Shoup, §4.7 "The RSA cryptosystem"): to generate a public key/private key pair, Bob
generates two very large, random primes `p` and `q` with `p ≠ q`, computes the modulus
`n := p * q`, selects an integer `e > 1` with `gcd(e, φ(n)) = 1` (Euler's phi function `φ`), and
computes the decryption exponent `d := e⁻¹ mod φ(n)` with the extended Euclidean algorithm. The
public key is the pair `(n, e)` and the private key is the pair `(n, d)`; `e` is the encryption
exponent and `d` the decryption exponent.

Translation dictionary used below: Euler's function `φ` is `Nat.totient` (written `n.totient`);
"`e > 1` with `gcd(e, φ(n)) = 1`" is the coprimality condition `e.Coprime (p * q).totient`; the
decryption exponent `d := e⁻¹ mod φ(n)` of the extended Euclidean algorithm is the stored
`Nat`-value `Nat.rsaDecryptionExponent p q e hcop` with owner `Nat.rsaDecryptionExponent_def`; and
the public/private key pairs `(n, e)` and `(n, d)` are `Nat.rsaPublicKey n e` and
`Nat.rsaPrivateKey n d`. The algorithmic steps themselves are constructors of that stored data and
recorded in the labeled `#check` block; the two genuine asserted facts of this item are the value of
`φ(n)` at the semiprime modulus and the coprimality that makes `e` a valid encryption exponent.

The randomness, size ("very large", "around 512 bits") and efficiency prose is implementation-scale
context, handled by `Remark 4.10.1`, and is deliberately not encoded as a Lean hypothesis.
-/

public section

namespace Nat

/-- Algorithm 4.10.1 (1): for distinct primes `p` and `q`, the RSA modulus `n = p * q` has Euler
totient `φ(n) = (p - 1) * (q - 1)`. This records the source's identity
`φ(n) = (p - 1)(q − 1)` for `n := p * q`; it is exactly `Nat.rsa_totient_semiprime` of
`Ch4/Remark_4_10_2.lean`, imported here so that later stages of this algorithm can use the
factorization to recover `φ(n)`. -/
theorem rsa_totient_semiprime_4101 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).totient = (p - 1) * (q - 1) :=
  sorry

/-- Algorithm 4.10.1 (2): the coprimality condition `gcd(e, φ(n)) = 1` of key generation, stated
against the recovered value of `φ(n)` so that the generated exponent `e` is usable in the
`(p - 1) * (q - 1)` form. Bob selects `e > 1` with `gcd(e, φ(p * q)) = 1`; this is the hypothesis
`Nat.rsaDecryptionExponent p q e hcop` and every subsequent decryption fact consumes. -/
theorem rsa_coprime_totient {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : e.Coprime (p * q).totient) :
    e.Coprime ((p - 1) * (q - 1)) :=
  sorry


/-- Form the two keys from the chosen primes and public exponent. -/
def rsaKeyPair (p q e : ℕ) (hcop : e.Coprime (p * q).totient) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (rsaPublicKey (p * q) e, rsaPrivateKey (p * q) (rsaDecryptionExponent p q e hcop))

theorem rsaKeyPair_spec (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 1 < e) (hcop : e.Coprime (p * q).totient) :
    let keys := rsaKeyPair p q e hcop
    keys.1 = (p * q, e) ∧ keys.2.1 = p * q ∧
      e * keys.2.2 ≡ 1 [MOD ((p - 1) * (q - 1))] := by
  sorry

end Nat

/-! Algorithm 4.10.1: the generated key material, all owned by the imported sibling item.

* `n := p * q` is the RSA modulus; `Nat.rsaPublicKey (p * q) e` is the source's public key `(n, e)`.
* `Nat.rsaPrivateKey (p * q) (Nat.rsaDecryptionExponent p q e hcop)` is the source's private key
  `(n, d)`, where `d := e⁻¹ mod φ(n)` is `Nat.rsaDecryptionExponent p q e hcop` (owner
  `Nat.rsaDecryptionExponent_def`) computed by the extended Euclidean algorithm.
* `ZMod (p * q).totient` is the residue ring in which `d` is the canonical inverse of `e`, and
  `ZMod.unitOfCoprime e hcop` is the canonical unit of `e`. -/

#check Nat.rsaPublicKey
#check Nat.rsaPrivateKey
#check Nat.rsaDecryptionExponent
#check Nat.rsaDecryptionExponent_def
#check ZMod.unitOfCoprime
