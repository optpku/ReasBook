/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size

/-!
# Remark 4.10.1: empirical sizes of the RSA modulus and the exponents

Remark 4.10.1 (Shoup, §4.7 "The RSA cryptosystem", closing the key-generation description):
*"In practice, the integers `n` and `d` are about 1024 bits in length, while `e` is usually
significantly shorter."*

Translation dictionary: `n = p * q` is the RSA modulus of distinct primes `p` and `q`, `e` is the
encryption exponent, `d = Nat.rsaDecryptionExponent p q e hcop` is the decryption exponent with
`hcop : e.Coprime (p * q).totient`, and bit length is `Nat.size`.

No Lean declaration is asserted for this remark. It is an empirical key-generation guideline about
*typical* parameter sizes: it carries no hypotheses, quantifier, distribution, or exactness, so the
phrases "about 1024 bits" and "usually significantly shorter" cannot be stated without adding
assumptions the source does not make. In particular, no fixed bit length or lower bound for `d`
follows from the source definitions (`d` may be small, e.g. `d = 1` when `e = (p * q).totient + 1`), so the
remark is recorded here as context only, for later RSA items to cite.
-/

-- Remark 4.10.1: in this remark, the length in bits of `n` and `d` is the canonical binary
-- bit length `Nat.size`, recorded here as check-only context; no size claim is asserted.
#check Nat.size
