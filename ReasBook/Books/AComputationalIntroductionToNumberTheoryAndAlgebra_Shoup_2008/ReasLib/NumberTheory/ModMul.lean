/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.GCD.Basic

/-!
# The mixed-radix residue map

For positive integers `a` and `b`, the map `τ` sends a pair `(s, t)` in `I_b × I_a = Fin b × Fin a`
to `(a * s + b * t) % (a * b)`, viewed as an element of `I_{a * b} = Fin (a * b)`. This is the map
whose bijectivity is equivalent to `gcd a b = 1`, since coprimality identifies `I_{a * b}` with the
product `I_a × I_b` via the Chinese remainder theorem.
-/

@[expose] public section

namespace Nat

/-- The mixed-radix residue map `τ : I_b × I_a → I_{a * b}` sending a pair `(s, t)` to
`(a * s + b * t) % (a * b)`. Positivity of `a` and `b` guarantees that the modulus `a * b` is
nonzero, so that the value is a well-defined element of `Fin (a * b)`. -/
def modMulMap (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Fin b × Fin a → Fin (a * b) :=
  fun p ↦ ⟨(a * p.1.val + b * p.2.val) % (a * b), Nat.mod_lt _ (Nat.mul_pos ha hb)⟩

/-- The value of the mixed-radix residue map `τ` on `(s, t)` is the natural number
`(a * s + b * t) % (a * b)`. -/
theorem modMulMap_apply {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : Fin b × Fin a) :
    (modMulMap a b ha hb p : ℕ) = (a * p.1.val + b * p.2.val) % (a * b) := sorry

/-- For positive integers `a` and `b`, the mixed-radix residue map `τ : I_b × I_a → I_{a * b}` is
bijective if and only if `a` and `b` are coprime. -/
theorem coprime_iff_bijective_modMulMap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Function.Bijective (modMulMap a b ha hb) ↔ a.Coprime b := sorry

end Nat

end
