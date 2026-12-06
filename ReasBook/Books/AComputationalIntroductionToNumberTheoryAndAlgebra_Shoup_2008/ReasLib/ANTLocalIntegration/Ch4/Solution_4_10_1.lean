/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Solution 4.10.1: decryption undoes encryption on units

Source (Shoup, §4.7 "The RSA cryptosystem"): for a unit `α ∈ Z*_n`, a decryption exponent `d`
satisfying `e * d ≡ 1 (mod φ(n))` recovers `α` from `α ^ e`, because Euler's theorem gives
`α ^ (e * d) = α ^ (1 + φ(n) k) = α`.

Translation: `Z*_n` is `(ZMod n)ˣ`, `φ(n)` is `Nat.totient n`, and the congruence is `Nat.ModEq`.
The general unit identity does not require the RSA factorization `n = p * q`; that specialization
is supplied by thin companions below, including the repository's concrete
`Nat.rsaDecryptionExponent`.

Statements only; every theorem body is `:= sorry`.
-/

namespace ZMod.Units

public section

/-- Solution 4.10.1: if `α ∈ Z*_n` and the decryption exponent `d` satisfies
`e * d ≡ 1 [MOD n.totient]`, then `(α ^ e) ^ d = α`. The exponent congruence is the source's
`e * d = 1 + φ(n) k`, and Euler's theorem (`ZMod.pow_totient`) supplies `α ^ φ(n) = 1`. -/
theorem rsaDecryptEncryptUnit (n e d : ℕ) (h : e * d ≡ 1 [MOD n.totient])
    (α : (ZMod n)ˣ) : (α ^ e) ^ d = α :=
  sorry

/-- Order-theoretic bridge for `rsaDecryptEncryptUnit`: for a unit `α` whose multiplicative order
divides `φ(n)`, any positive `e * d` with `e * d ≡ 1 [MOD n.totient]` still satisfies
`(α ^ e) ^ d = α`. -/
theorem rsaDecryptEncryptUnit_orderOf (n e d : ℕ) (h : e * d ≡ 1 [MOD n.totient])
    (α : (ZMod n)ˣ) (horder : orderOf α ∣ n.totient) (hpos : 0 < e * d) :
    (α ^ e) ^ d = α :=
  sorry

/-- Specialization of `rsaDecryptEncryptUnit` to the RSA modulus `n = p * q` and the concrete
decryption exponent `Nat.rsaDecryptionExponent p q e hcop` supplied by the extended Euclidean
algorithm. -/
theorem rsaDecryptEncryptExponent (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : e.Coprime (p * q).totient) (α : (ZMod (p * q))ˣ) :
    (α ^ e) ^ Nat.rsaDecryptionExponent p q e hcop = α :=
  sorry

end

end ZMod.Units

-- Canonical anchors used by this solution.
#check @ZMod.pow_totient
#check @orderOf_dvd_iff_pow_eq_one
#check @Nat.rsa_decryptionExponent_modEq_one
#check @Nat.rsaDecryptionExponent
