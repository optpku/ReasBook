/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_3_Factoring
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient

/-!
# Remark 4.10.3: computing the RSA decryption exponent is no easier than factoring `n`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 119.




Only the number-theoretic content of the remark is encoded. The surrounding prose — that this line
of attack is "ineffective", that computing `d` is "equivalent to" factoring `n`, and the closing
observation that an adversary might still compute `β ^ d` for an encrypted message `β` — is a
complexity/security claim, and this repository carries no model of computational complexity (the
same policy as `Remark_4_10_2`); it is recorded here as context only and deliberately *not*
formalized.

Translation dictionary: the source's `φ(n)` is `Nat.totient n`; "`d` the decryption exponent" is
the concrete value `Nat.rsaDecryptionExponent p q e hcop` of `Ch4/Remark_4_10_2.lean`; "`e * d - 1`
is a multiple of `φ(n)`" is `(p * q).totient ∣ e * rsaDecryptionExponent p q e hcop - 1`; and "we
can factor `n`" is the existence of a bundled `Nat.NontrivialFactor (p * q)`, with the §10.4
reduction owned by `Nat.nontrivialFactor_of_dvd_totient_multiple`.

Clause map for this label: (1) `e * d - 1` is a multiple of `φ(n)`; (2) that multiple is nonzero;
(3) a decryption exponent therefore yields a factorization of `n`.
-/

public section

namespace Nat

/-- Remark 4.10.3 (1): if `d` is the RSA decryption exponent recovered from the factorization
`n = p * q`, then `e * d - 1` is a multiple of `φ(n)`. This is the source's "`e * d - 1` would be a
multiple of `φ(n)`", obtained from the congruence `e * d ≡ 1 (mod φ(n))` of `Remark_4_10_2`. -/
theorem dvd_totient_of_decryptionExponent {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : e.Coprime (p * q).totient) :
    (p * q).totient ∣ e * rsaDecryptionExponent p q e hcop - 1 :=
  sorry

/-- Remark 4.10.3 (2): the multiple `e * d - 1` of `φ(n)` produced by a decryption exponent is
nonzero. The source's reduction consumes a *nonzero* multiple, so this companion records that the
value handed to `Nat.nontrivialFactor_of_dvd_totient_multiple` is genuinely nonzero rather than
letting `e * d - 1 = 0` collapse the hypothesis. -/
theorem decryptionExponent_multiple_ne_zero {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (he : 1 < e) (hcop : e.Coprime (p * q).totient) :
    e * rsaDecryptionExponent p q e hcop - 1 ≠ 0 :=
  sorry

/-- Remark 4.10.3 (3): a decryption exponent yields a factorization of the RSA modulus `n = p * q`.
Composing clause (1) — `φ(n)` divides the nonzero multiple `e * d - 1` — with the §10.4 reduction
`Nat.nontrivialFactor_of_dvd_totient_multiple` exhibits a nontrivial divisor of `p * q`, which is
the source's "given any multiple of `φ(n)`, we can easily factor `n`" applied to the decryption
exponent. The bundled-factor form is available through
`Nat.nontrivialFactor_of_dvd_totient_multiple'` and `Nat.NontrivialFactor.mem_iff`. -/
theorem nontrivialFactor_of_decryptionExponent {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hcop : e.Coprime (p * q).totient) :
    ∃ g, g ∣ p * q ∧ 1 < g ∧ g < p * q :=
  sorry

end Nat
