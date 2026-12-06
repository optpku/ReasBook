/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

/-!
# Proposition 12.6.1: the Hensel square-lifting congruence

Source (Shoup, §12.5.2 "Prime-power modulus"): for a prime `p`, `f ≥ 1`, and integers `b, h`,
setting `c = b + p ^ f h` gives
`c ^ 2 ≡ (b + p ^ f h) ^ 2 ≡ b ^ 2 + 2 b p ^ f h + p ^ (2 f) h ^ 2 ≡ b ^ 2 + 2 b p ^ f h`
modulo `p ^ (f + 1)`.

The prime condition on `p` is not used by this computation (which holds for every `p ≠ 0`);
the statement keeps the honest hypothesis `0 < p` and the exponent side condition `1 ≤ f`, which
is what makes `p ^ (f + 1)` divide `p ^ (2 f)`. The main entry packages the chain as the single
congruence between the square `c ^ 2` and the linearized form `b ^ 2 + 2 b p ^ f h`.

Statements only; the proof body is `:= sorry`.
-/

@[expose] public section

open Int

namespace Int

/-- Proposition 12.6.1 (1): the endpoints of the displayed chain, namely
`(b + p ^ f h) ^ 2 ≡ b ^ 2 + 2 b p ^ f h [ZMOD p ^ (f + 1)]`.
The intermediate expansion and the vanishing of the `p ^ (2 f) h ^ 2` tail modulo `p ^ (f + 1)`
are exposed separately as `Int.henselLift_sq_expand`, `Int.henselLift_expand_modEq`, and
`Int.henselLift_tail`. The hypotheses are `0 < p` and `1 ≤ f`; primality of `p` is not needed. -/
theorem henselLift_sq_modEq {p f : ℕ} {b h : ℤ} (hp : 0 < p) (hf : 1 ≤ f) :
    (b + (p : ℤ) ^ f * h) ^ 2 ≡ b ^ 2 + 2 * b * (p : ℤ) ^ f * h [ZMOD (p : ℤ) ^ (f + 1)] :=
  sorry

/-- Proposition 12.6.1 (2): the exact integer expansion
`(b + p ^ f h) ^ 2 = b ^ 2 + 2 b p ^ f h + p ^ (2 f) h ^ 2`, with `c = b + p ^ f h`. -/
theorem henselLift_sq_expand {p f : ℕ} {b h : ℤ} (hp : 0 < p) (hf : 1 ≤ f) :
    (b + (p : ℤ) ^ f * h) ^ 2 = b ^ 2 + 2 * b * (p : ℤ) ^ f * h + (p : ℤ) ^ (2 * f) * h ^ 2 :=
  sorry

/-- Proposition 12.6.1 (3): the quadratic tail vanishes modulo `p ^ (f + 1)`, since `1 ≤ f` gives
`p ^ (f + 1) ∣ p ^ (2 f)`; thus
`b ^ 2 + 2 b p ^ f h + p ^ (2 f) h ^ 2 ≡ b ^ 2 + 2 b p ^ f h [ZMOD p ^ (f + 1)]`. -/
theorem henselLift_expand_modEq {p f : ℕ} {b h : ℤ} (hp : 0 < p) (hf : 1 ≤ f) :
    b ^ 2 + 2 * b * (p : ℤ) ^ f * h + (p : ℤ) ^ (2 * f) * h ^ 2 ≡
      b ^ 2 + 2 * b * (p : ℤ) ^ f * h [ZMOD (p : ℤ) ^ (f + 1)] :=
  sorry

/-- Proposition 12.6.1 (4): the square of `b + p ^ f h` is congruent to the exact expansion
`b ^ 2 + 2 b p ^ f h + p ^ (2 f) h ^ 2` modulo `p ^ (f + 1)`. -/
theorem henselLift_tail {p f : ℕ} {b h : ℤ} (hp : 0 < p) (hf : 1 ≤ f) :
    (b + (p : ℤ) ^ f * h) ^ 2 ≡
      b ^ 2 + 2 * b * (p : ℤ) ^ f * h + (p : ℤ) ^ (2 * f) * h ^ 2 [ZMOD (p : ℤ) ^ (f + 1)] :=
  sorry

/-- Proposition 12.6.1 (5): in the modular class `ZMod (p ^ (f + 1))`, the square of the
lifted value `b + p ^ f h` equals the linearized form `b ^ 2 + 2 b p ^ f h`. -/
theorem henselLift_zmod {p f : ℕ} {b h : ℤ} (hp : 0 < p) (hf : 1 ≤ f) :
    (((b + (p : ℤ) ^ f * h : ℤ) : ZMod (p ^ (f + 1)))) ^ 2 =
      ((b ^ 2 + 2 * b * (p : ℤ) ^ f * h : ℤ) : ZMod (p ^ (f + 1))) :=
  sorry

end Int
