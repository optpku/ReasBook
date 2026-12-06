/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Frobenius

/-!
# Example 7.6.8: the freshman's dream and the Frobenius endomorphism

Source label: **Example 7.6.8** (printed in the source as Example 7.48).

If `R` has prime characteristic `p`, then `(a + b) ^ p = a ^ p + b ^ p` for all `a b : R`;
together with `(a * b) ^ p = a ^ p * b ^ p` and `1 ^ p = 1`, the map `a ↦ a ^ p` is a ring
endomorphism of `R`. Mathlib's canonical owners are the binomial-expansion identity
`add_pow_char` and the bundled `frobenius R p : R →+* R`, whose multiplicativity and unit
laws are the bundled `RingHom` laws. This item is pure canonical reuse, so it is recorded as
a labeled `#check` block rather than by duplicating those theorems locally.
-/

public section

/- **Example 7.6.8** (freshman's dream). For `R` a commutative ring of prime characteristic
`p`, all binomial coefficients `p.choose k` vanish in `R` for `0 < k < p`, leaving

  `add_pow_char : (a + b) ^ p = a ^ p + b ^ p`,

the identity `(a * b) ^ p = a ^ p * b ^ p` (`RingHom.map_pow`) and `1 ^ p = 1`
(`RingHom.map_one`). The map `a ↦ a ^ p` is therefore the ring endomorphism
`frobenius R p`, with computation rule `frobenius_def : frobenius R p a = a ^ p`. -/
#check add_pow_char
#check frobenius
#check frobenius_def
#check RingHom.map_pow
#check RingHom.map_one

end
