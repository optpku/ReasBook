/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Remark 4.10.2: factoring `n` recovers the RSA decryption exponent

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 118.







The one genuine mathematical assertion of the remark is the reduction: knowledge of the
factorization `n = p · q` (hence of `φ(n) = (p - 1)(q - 1)`) determines `d`. Formalized below is
exactly that number-theoretic core, together with the operational identity `(α ^ e) ^ d = α` that
makes `d` a decryption exponent.

Translation dictionary used below: the source's `φ(n)` is `Nat.totient n` (written `n.totient`),
rendering `φ(n) = (p - 1)(q - 1)` for the RSA modulus `n = p * q`; "`e` is a valid public exponent"
is the canonical mathlib predicate `e.Coprime ((p * q).totient)`, whose owner `ZMod.unitOfCoprime`
produces the unit `e ∈ (ZMod (φ n))ˣ`; the source's "same algorithm used by Bob", the extended
Euclidean algorithm, delivers the inverse unit `(ZMod.unitOfCoprime e hcop)⁻¹`, whose canonical
residue of that inverse unit is packaged as the named value `Nat.rsaDecryptionExponent p q e hcop`,
the decryption exponent `d`; and the residue ring `Z_n` is `ZMod (p * q)`.

Clause map for this label: (1) `φ(p * q) = (p - 1) * (q - 1)`; (2) `e * d ≡ 1 [MOD φ(p * q)]`; (3)
`d < φ(p * q)`, i.e. `d` is the canonical residue; (4) `(α ^ e) ^ d = α` for all `α : ZMod (p * q)`.
-/

public section

namespace Nat

/-- Remark 4.10.2 (1): for distinct primes `p` and `q`, the RSA modulus `n = p * q` has Euler
totient `φ(n) = (p - 1) * (q - 1)`. This is the source's `ϕ(n) = (p − 1)(q − 1)`, the datum that
makes the decryption exponent recoverable from the factorization of `n`. -/
theorem rsa_totient_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p * q).totient = (p - 1) * (q - 1) :=
  sorry

/-- The RSA decryption exponent `d := e⁻¹ mod φ(n)` of the source, where `n = p * q` and
`e.Coprime (p * q).totient` is the hypothesis that `e` is a valid encryption exponent. This is the
explicit residue of the inverse unit `(ZMod.unitOfCoprime e hcop)⁻¹` in `ZMod (p * q).totient`,
i.e. the value the extended Euclidean algorithm produces. -/
def rsaDecryptionExponent (p q e : ℕ) (hcop : e.Coprime (p * q).totient) : ℕ :=
  ((ZMod.unitOfCoprime e hcop)⁻¹ : ZMod (p * q).totient).val

/-- Definitional companion for `Nat.rsaDecryptionExponent`: the decryption exponent is the
canonical residue `((ZMod.unitOfCoprime e hcop)⁻¹ : ZMod (p * q).totient).val` of the inverse
encryption-exponent unit, so downstream users can unfold `d` through this named `_def` lemma
instead of reasoning about the coercion. -/
theorem rsaDecryptionExponent_def (p q e : ℕ) (hcop : e.Coprime (p * q).totient) :
    rsaDecryptionExponent p q e hcop
      = ((ZMod.unitOfCoprime e hcop)⁻¹ : ZMod (p * q).totient).val :=
  sorry

/-- Remark 4.10.2 (2): given the factorization `n = p * q` of the RSA modulus, an adversary
computes the decryption exponent `d := (e⁻¹ : ZMod φ(n)).val`, which satisfies the congruence
`e * d ≡ 1 (mod φ(n))`.
This is the formal content of "he could easily compute the decryption exponent `d` himself using
the same algorithm used by Bob", stated with the explicit residue `d` rather than an existence
claim. -/
theorem rsa_decryptionExponent_modEq_one {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : e.Coprime (p * q).totient) :
    e * rsaDecryptionExponent p q e hcop ≡ 1 [MOD (p * q).totient] :=
  sorry

/-- Remark 4.10.2 (3): the recovered decryption exponent `d = (e⁻¹ : ZMod φ(n)).val` is the
canonical residue in `[0, φ(n))`, so it is a genuine natural-number exponent rather than an
arbitrary representative of the inverse class. -/
theorem rsa_decryptionExponent_val {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : e.Coprime (p * q).totient) :
    rsaDecryptionExponent p q e hcop < (p * q).totient :=
  sorry

/-- Remark 4.10.2 (4): the source's display (4.24): with `d` the decryption exponent recovered
above, decryption undoes encryption in `Z_n`, i.e. `(α ^ e) ^ d = α` for every `α : ZMod (p * q)`.
This bridges the `Nat`-level exponent recovery to the actual RSA operation. -/
theorem rsa_decrypt_encrypt {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : e.Coprime (p * q).totient) (α : ZMod (p * q)) :
    (α ^ e) ^ rsaDecryptionExponent p q e hcop = α :=
  sorry

/-- The source's public key `(n, e)` of the RSA cryptosystem, recorded as an explicit pair of
natural numbers rather than a bundled structure with vacant fields. -/
abbrev rsaPublicKey (n e : ℕ) : ℕ × ℕ :=
  (n, e)

/-- The source's private key `(n, d)` of the RSA cryptosystem, where `d` is the decryption exponent
recovered from the factorization of `n`; recorded as an explicit pair of natural numbers. -/
abbrev rsaPrivateKey (n d : ℕ) : ℕ × ℕ :=
  (n, d)

end Nat

/-! Canonical owners and tools cited by the surrounding source, recorded for reuse:

* `Nat.totient_mul` — multiplicativity `φ(m * n) = φ m * φ n` for coprime `m`, `n`, the tool behind
  clause (1).
* `Nat.totient_prime` — `φ p = p - 1` for a prime `p`, the other ingredient of clause (1).
* `ZMod.unitOfCoprime` — the canonical unit `e ∈ (ZMod φ(n))ˣ` attached to the coprimality
  hypothesis `e.Coprime φ(n)`.
* `ZMod.coe_unitOfCoprime` — the coercion `↑(ZMod.unitOfCoprime e h) = e`, identifying the unit
  with the source's exponent.
* `ZMod.mul_val_inv` — `e * (e⁻¹ : ZMod φ(n)).val = 1` in `ZMod φ(n)`, the ring-level form of
  clause (2).
* `ZMod.val_lt` — the canonical-residue bound behind clause (3).
* `ZMod.pow_totient` — the Fermat–Euler totient theorem `x ^ φ(n) = 1` for `x ∈ (ZMod n)ˣ`, the
  tool behind clause (4).
* `Nat.ModEq.pow_totient` — its `Nat`-level form `x ^ φ(n) ≡ 1 [MOD n]` for `x` coprime to `n`.
* `Nat.ModEq` — the congruence relation `≡ [MOD _]` used for clause (2). -/

#check Nat.totient_mul
#check Nat.totient_prime
#check ZMod.unitOfCoprime
#check ZMod.coe_unitOfCoprime
#check ZMod.mul_val_inv
#check ZMod.val_lt
#check ZMod.pow_totient
#check Nat.ModEq.pow_totient
#check Nat.ModEq
