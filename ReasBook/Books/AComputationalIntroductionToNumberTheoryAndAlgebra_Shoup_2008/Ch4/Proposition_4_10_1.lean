/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_10_2
public import Mathlib.Data.ZMod.Basic

/-!
# Proposition 4.10.1: decryption undoes encryption

Source (Shoup, §4.7 "The RSA cryptosystem"): "The most basic requirement of any encryption scheme
is that decryption should 'undo' encryption. In this case, this means that for all `α ∈ Z_n`, we
should have

`(α ^ e) ^ d = α`  (display 4.24),

where `n = p * q` is the RSA modulus, `e` is a valid encryption exponent coprime to `φ(n)`, and
`d := e⁻¹ mod φ(n)` is the decryption exponent."

This labelled item is a pure canonical-reuse entry: the mathematical content of display (4.24) is
already owned by `Nat.rsa_decrypt_encrypt` (Remark 4.10.2 clause (4)), whose statement is

`{p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcop : e.Coprime (p * q).totient)`
`(α : ZMod (p * q)) : (α ^ e) ^ rsaDecryptionExponent p q e hcop = α`.

The source's hypotheses are exactly the canonical ones: `p`, `q` distinct primes, `e` coprime to
`φ(p * q)`, and `α` an arbitrary residue. Following the declaration ladder, the label is attached
to a canonical `#check` anchor rather than to a duplicate alias; the operational Algorithm 4.10.2
restatement `Nat.rsaDecrypt_rsaEncrypt` is recorded in the anchor block rather than re-declared.

Translation dictionary: the residue ring `Z_n` is `ZMod (p * q)`; "`e` is a valid encryption
exponent" is `e.Coprime ((p * q).totient)`; the decryption exponent `d := e⁻¹ mod φ(n)` is the
existing concrete value `Nat.rsaDecryptionExponent p q e hcop` of Remark 4.10.2.
-/

public section

namespace Nat

/-
Proposition 4.10.1 (display 4.24): decryption undoes encryption, i.e. `(α ^ e) ^ d = α` for all
`α ∈ Z_n`, where `n = p * q` are distinct primes and `d := Nat.rsaDecryptionExponent p q e hcop`
is the decryption exponent. The identity is already owned by the canonical theorem
`Nat.rsa_decrypt_encrypt`, whose exact statement (distinct primes `p`, `q`,
`e.Coprime (p * q).totient`, `α : ZMod (p * q)`) is this item's translation of the source;
downstream users should cite that owner directly.
-/
#check Nat.rsa_decrypt_encrypt

end Nat

/-! Canonical owners and tools cited by the source, recorded for reuse: the display's identity is
owned by `Nat.rsa_decrypt_encrypt` (Remark 4.10.2 clause (4)); its operational restatement through
the named maps of Algorithm 4.10.2 is `Nat.rsaDecrypt_rsaEncrypt`; the concrete decryption exponent
`d := e⁻¹ mod φ(n)` is `Nat.rsaDecryptionExponent` with definitional companion
`Nat.rsaDecryptionExponent_def`; the two algorithm steps are `Nat.rsaEncrypt` and
`Nat.rsaDecrypt`; and `pow_mul` turns `(α ^ e) ^ d` into `α ^ (e * d)`, the first step of the
source's proof. -/

#check Nat.rsa_decrypt_encrypt
#check Nat.rsaDecrypt_rsaEncrypt
#check Nat.rsaDecryptionExponent
#check Nat.rsaDecryptionExponent_def
#check Nat.rsaEncrypt
#check Nat.rsaDecrypt
#check pow_mul
