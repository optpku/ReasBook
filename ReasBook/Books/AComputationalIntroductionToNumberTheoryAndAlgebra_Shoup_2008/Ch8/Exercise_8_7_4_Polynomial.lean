/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial evaluation hash families

For a modulus `p` and a degree bound `ℓ`, the hash family `evalHash p ℓ` evaluates the polynomial
with coefficient vector `s : Fin (ℓ + 1) → ZMod p` at the key `r : ZMod p`:
`Φ_r(s) = s 0 + s 1 * r + ⋯ + s ℓ * r ^ ℓ`. This is the source family of §8.7 used to build an
`ℓ/p`-almost universal family over the prime field `ZMod p`.

The evaluation map `evalHash p ℓ` is the concrete data owner; downstream exercises composing hash
families can import it directly.
-/

public section

namespace HashFamily

/-- The polynomial evaluation hash function `Φ_r(s) = ∑ i, s i * r ^ (i : ℕ)` for a key
`r : ZMod p`, evaluating the coefficient vector `s : Fin (ℓ + 1) → ZMod p`. This is the source
map `(s_0, …, s_ℓ) ↦ s_0 + s_1 r + ⋯ + s_ℓ r^ℓ`. -/
def evalHash (p ℓ : ℕ) (r : ZMod p) (s : Fin (ℓ + 1) → ZMod p) : ZMod p :=
  ∑ i : Fin (ℓ + 1), s i * r ^ (i : ℕ)

/-- Value formula for `evalHash`: it unfolds to the source polynomial expression
`s_0 + s_1 r + ⋯ + s_ℓ r^ℓ`, exposed through the `Finset` sum over `Fin (ℓ + 1)`. -/
theorem evalHash_apply (p ℓ : ℕ) (r : ZMod p) (s : Fin (ℓ + 1) → ZMod p) :
    evalHash p ℓ r s = ∑ i : Fin (ℓ + 1), s i * r ^ (i : ℕ) :=
  sorry

end HashFamily
