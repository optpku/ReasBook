/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Remark 4.3.1: the extended Euclidean algorithm computes modular inverses

Source (Shoup, §4.3 "Computing modular inverses and Chinese remaindering", opening remark):
"An important application of the extended Euclidean algorithm is to the problem of computing
multiplicative inverses in `ℤₙ`." This remark is the set-up for Theorem 4.5: run the extended
Euclidean algorithm on `(n, b)` with `0 ≤ b < n` to obtain `d = gcd(n, b)` and the Bézout
identity `n * s + b * t = d`. If `d ≠ 1` then `b` has no inverse modulo `n`; if `d = 1` then the
EEA coefficient `t` is a multiplicative inverse of `b` modulo `n`, and its canonical residue is the
value `b⁻¹ mod n` in `ℤₙ`.

Translation dictionary used below. The EEA coefficients are mathlib's `Int.gcdA` and `Int.gcdB`,
with the Bézout identity `Int.gcd_eq_gcd_ab`: `↑(gcd b n) = b * b.gcdA n + n * b.gcdB n`. The
source's `d = gcd(n, b)` is `Int.gcd b n`. In `Int.gcd_eq_gcd_ab`
`↑(gcd b n) = b * b.gcdA n + n * b.gcdB n` the coefficient of `b` is `Int.gcdA b n`, so the
source's EEA coefficient `t` of `b` is `Int.gcdA b n` (`Int.gcdB b n` is the coefficient of `n`),
and `d = 1` is `Int.gcd b n = 1`.
The residue ring `ℤₙ` is `ZMod n` with `n : ℕ` (`↑n` its modulus in `Int.gcd`), and
"the value `b⁻¹ mod n`" is the canonical inverse
`(b : ZMod n)⁻¹`, whose residue `(b : ZMod n)⁻¹.val` lies in `{0, …, n - 1}` by
`ZMod.val_lt`.
"`t` is a multiplicative inverse of `b` modulo `n`" is the congruence `b * t ≡ 1 [ZMOD n]`
(mathlib's `Int.ModEq`).

The remark also carries the algorithmic/cost framing "we can compute `b⁻¹ mod n` in time
`O(len(n)²)`". This repository has no model of computational complexity, so — following the
precedent of `Ch4/Remark_4_10_2.lean` — the running-time prose is recorded here as context only
and is deliberately *not* encoded as a Lean statement.

Clause map for this label: (1) when `gcd(b, n) = 1`, the EEA coefficient `Int.gcdA b n` satisfies
`b * Int.gcdA b n ≡ 1 [ZMOD n]`, i.e. it is a multiplicative inverse of `b` modulo `n`; (2) the
canonical residue `(Int.gcdA b n : ZMod n)` is the value `b⁻¹ mod n` in `ℤₙ`, namely
`(b : ZMod n)⁻¹`; (3) the source-faithful existence form: `b` has a multiplicative inverse modulo
`n`.
-/

public section

namespace Int

/-- Remark 4.3.1 (1): when `gcd(b, n) = 1`, the extended Euclidean algorithm applied to
`(n, b)` produces the Bézout coefficient `t = Int.gcdA b n` of `b`, which is a multiplicative
inverse of `b` modulo `n`, i.e. `b * t ≡ 1 [ZMOD n]`. This is the source's "if `d = 1`, then
`t` is a multiplicative inverse of `b` modulo `n`", stated with the explicit EEA coefficient
`Int.gcdA`. The assumption `0 < n` is kept so the source's `0 ≤ b < n` modulus hypothesis is
respected. -/
theorem gcdA_mul_modEq_one (b : ℤ) (n : ℕ) (hcop : Int.gcd b n = 1) (hn : 0 < n) :
    b * Int.gcdA b n ≡ 1 [ZMOD n] :=
  sorry

/-- Remark 4.3.1 (2): under `gcd(b, n) = 1`, the canonical residue of the EEA coefficient
`Int.gcdA b n` in `ℤₙ` is exactly the value `b⁻¹ mod n`, i.e. the canonical inverse
`(b : ZMod n)⁻¹`. This identifies the extended Euclidean algorithm's output with the standard
`ZMod` modular-inverse owner, so downstream users can rewrite `(b : ZMod n)⁻¹` in terms of
`Int.gcdA`. The residue lies in `{0, …, n - 1}` by `ZMod.val_lt`. -/
theorem gcdA_cast_eq_inv (b : ℤ) (n : ℕ) (hcop : Int.gcd b n = 1) (hn : 0 < n) :
    (Int.gcdA b n : ZMod n) = (b : ZMod n)⁻¹ :=
  sorry

/-- Remark 4.3.1 (3): source-faithful existence form. If `gcd(b, n) = 1` then `b` has a
multiplicative inverse modulo `n`, namely the extended Euclidean algorithm's Bézout coefficient
`t = Int.gcdA b n`. This is the remark's "computing multiplicative inverses in `ℤₙ`" content,
stated as the existence of an integer `t` with `b * t ≡ 1 [ZMOD n]`. -/
theorem exists_mul_modEq_one (b : ℤ) (n : ℕ) (hcop : Int.gcd b n = 1) (hn : 0 < n) :
    ∃ t : ℤ, b * t ≡ 1 [ZMOD n] :=
  sorry

end Int

-- Canonical anchors reused by this item: the extended Euclidean algorithm's Bézout coefficients,
-- the Bézout identity, the coprimality hypothesis, the congruence API, and the `ZMod` inverse
-- owners that give the source's value `b⁻¹ mod n` together with its `{0, …, n - 1}` range.
#check Int.gcdA
#check Int.gcdB
#check Int.gcd_eq_gcd_ab
#check Int.gcd_one_left
#check Int.gcd_eq_one_iff
#check Int.ModEq
#check Int.modEq_iff_dvd
#check ZMod.coe_int_val_inv_mul
#check ZMod.coe_int_mul_val_inv
#check ZMod.coe_int_mul_inv_eq_one
#check ZMod.val_lt

end
