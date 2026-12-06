/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Power laws for residue classes

Power identities for elements of the residue ring `ZMod n` and for its unit group `(ZMod n)ˣ`,
with natural and integer exponents respectively.
-/

public section

namespace ZMod

/-- For residue classes `α β : ZMod n` and natural numbers `k`, `ℓ`, the identities
`(α ^ ℓ) ^ k = α ^ (k * ℓ)`, `(α ^ ℓ) ^ k = (α ^ k) ^ ℓ`, `α ^ (k + ℓ) = α ^ k * α ^ ℓ`, and
`(α * β) ^ k = α ^ k * β ^ k` all hold. -/
theorem pow_laws_nat {n : ℕ} (α β : ZMod n) (k ℓ : ℕ) :
    (α ^ ℓ) ^ k = α ^ (k * ℓ) ∧ (α ^ ℓ) ^ k = (α ^ k) ^ ℓ ∧
      α ^ (k + ℓ) = α ^ k * α ^ ℓ ∧ (α * β) ^ k = α ^ k * β ^ k :=
  sorry

/-- For units `α β : (ZMod n)ˣ` and integers `k`, `ℓ`, the identities
`(α ^ ℓ) ^ k = α ^ (k * ℓ)`, `(α ^ ℓ) ^ k = (α ^ k) ^ ℓ`, `α ^ (k + ℓ) = α ^ k * α ^ ℓ`, and
`(α * β) ^ k = α ^ k * β ^ k` all hold. -/
theorem pow_laws_int {n : ℕ} (α β : (ZMod n)ˣ) (k ℓ : ℤ) :
    (α ^ ℓ) ^ k = α ^ (k * ℓ) ∧ (α ^ ℓ) ^ k = (α ^ k) ^ ℓ ∧
      α ^ (k + ℓ) = α ^ k * α ^ ℓ ∧ (α * β) ^ k = α ^ k * β ^ k :=
  sorry

end ZMod

end
