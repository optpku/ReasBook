/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_10_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_10_2
public import Mathlib.Data.Nat.ModEq

/-!
# Solution 4.10.2: display (4.24) holds for every residue, not only for units

Source (Shoup, §4.7 "The RSA cryptosystem"): to show that `(α ^ e) ^ d = α` for every
`α ∈ Z_n` with `n = p * q`, write `α = [a]_n` and split on whether `a ≡ 0 (mod p)`. In that
case `a ^ (e * d) ≡ 0 ≡ a (mod p)`; otherwise Fermat/Euler gives `a ^ (e * d) ≡ a (mod p)` because
`e * d - 1 = φ(n) * k` is a multiple of `p - 1`, a multiple of the multiplicative order of `a`
modulo `p`. The same congruence holds modulo `q`, and since `p` and `q` are coprime they combine
to `a ^ (e * d) ≡ a (mod n)`, i.e. display (4.24).

Translation dictionary used below: `Z_n` is `ZMod (p * q)`; the representative `a` of `α = [a]_n`
is not exposed in the public statement, since `ZMod` quotient equality is the correct equality
layer; the congruence `e * d = 1 + φ(n) k` is recorded as `e * d ≡ 1 [MOD φ(n)]`; and the
decryption exponent is the existing owner `Nat.rsaDecryptionExponent` of Remark 4.10.2, whose
identity is cited below as `Nat.rsa_decrypt_encrypt`.

The new mathematical content of this solution is the prime-level all-residues lemma
`Nat.pow_eq_self_of_modEq_one`: an exponent congruent to `1` modulo `p - 1` makes the power map the
identity on the whole residue ring `ZMod p`, zero residues included. It is the step proved by the
source modulo `p` (and, verbatim, modulo `q`). Display (4.24) itself, and the assembly over the
coprime factors `p` and `q`, are already owned by `Nat.rsa_decrypt_encrypt`; the operational form
is `Nat.rsaDecrypt_rsaEncrypt`, and the exponent congruence is
`Nat.rsa_decryptionExponent_modEq_one`. Those are recorded in the `#check` block at the end.
-/

public section

namespace Nat

/-- Solution 4.10.2: the prime-level step of the all-residues argument. For a prime `p` and an
exponent `E ≡ 1 [MOD p - 1]`, every residue `a : ZMod p` is fixed by the `E`-th power map. This
is the source's split modulo `p`: if `a = 0` then `a ^ E = 0 = a` trivially, and if `a ≠ 0` then
`a ^ E = a ^ (1 + (p - 1) * k)` and Fermat/Euler (`a ^ (p - 1) = 1`) gives
`a ^ E = a * (a ^ (p - 1)) ^ k = a`. The same statement holds verbatim modulo `q`. -/
theorem pow_eq_self_of_modEq_one (p E : ℕ) (hp : p.Prime) (hpos : 0 < E) (hE : E ≡ 1 [MOD p - 1])
    (a : ZMod p) :
    a ^ E = a :=
  sorry

end Nat

/-! Canonical owners reused by this solution: display (4.24) as proved in Remark 4.10.2, its
operational ciphertext-map form from Algorithm 4.10.2, and the exponent congruence. -/

#check Nat.rsa_decrypt_encrypt
#check Nat.rsaDecrypt_rsaEncrypt
#check Nat.rsa_decryptionExponent_modEq_one
