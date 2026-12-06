/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2

public section

namespace Nat

/-
Definition 4.10.1: the RSA public and private keys, and the exponent names

Source (Shoup, §4.7 "The RSA cryptosystem"): after key generation — Bob picks distinct primes
`p ≠ q`, sets `n := p * q`, selects an integer `e > 1` with `gcd(e, φ(n)) = 1`, and computes
`d := e⁻¹ mod φ(n)` — the source states:

"The public key is the pair `(n, e)`, and the private key is the pair `(n, d)`. The integer `e` is
called the 'encryption exponent' and `d` is called the 'decryption exponent.'"

This labelled item is a pure naming/clause definition with no new computation: the objects it names
already have canonical owners in the transitive dependency `Ch4.Remark_4_10_2`, so following the
declaration ladder the label is attached to a canonical `#check` anchor rather than to a duplicate
alias or wrapper.

Translation dictionary used below: the RSA modulus `n = p * q` is the product of the two primes;
`φ(n)` is `Nat.totient n` (written `n.totient`); "`gcd(e, φ(n)) = 1`", i.e. a valid encryption
exponent, is the canonical hypothesis `e.Coprime (p * q).totient`; the decryption exponent
`d := e⁻¹ mod φ(n)` is the existing concrete value `Nat.rsaDecryptionExponent p q e hcop`; the
public key `(n, e)` is `Nat.rsaPublicKey (p * q) e` and the private key `(n, d)` is
`Nat.rsaPrivateKey (p * q) d`.

The three checks below are the single label-associated entry: `Nat.rsaPublicKey (n e : ℕ) : ℕ × ℕ`
owns the public key pair `(n, e)` with encryption exponent `e = (Nat.rsaPublicKey n e).2`;
`Nat.rsaPrivateKey (n d : ℕ) : ℕ × ℕ` owns the private key pair `(n, d)` with decryption exponent
`d = (Nat.rsaPrivateKey n d).2`; and `Nat.rsaDecryptionExponent (p q e : ℕ)
(hcop : e.Coprime (p * q).totient) : ℕ` is the concrete `d := e⁻¹ mod φ(n)`, giving
`Nat.rsaPrivateKey (p * q) (Nat.rsaDecryptionExponent p q e hcop)` in a key-generation context.
-/

#check Nat.rsaPublicKey
#check Nat.rsaPrivateKey
#check Nat.rsaDecryptionExponent

end Nat
