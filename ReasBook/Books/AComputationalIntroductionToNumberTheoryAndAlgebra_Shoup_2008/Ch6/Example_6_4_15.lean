/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Example 6.4.15: reduction `ℤ_{n₂} ⟶ ℤ_{n₁}` for `n₁ ∣ n₂` (Shoup, Example 6.49)

Shoup, Example 6.49, carried under this item's label `Example 6.4.15`. For positive integers
`n₁, n₂` with `n₁ ∣ n₂`, the natural map `ρ : ℤ ⟶ ℤ_{n₁}` is a surjective group homomorphism
with kernel `n₁ℤ`. Since `H := n₂ℤ ⊆ n₁ℤ = ker ρ`, Theorem 6.4.6 yields the surjective
homomorphism `ρ̄ : ℤ_{n₂} ⟶ ℤ_{n₁}` sending `[a]_{n₂}` to `[a]_{n₁}`.

Translation. The map `ρ` is mathlib's `Int.castAddHom (ZMod n₁)` and the induced map `ρ̄` is
mathlib's canonical `ZMod.castHom h (ZMod n₁)`, since `ℤ_{n₂}` is already `ℤ ⧸ n₂ℤ`; its value
formula is `ZMod.cast`. No new data wrapper is needed. The source's positivity of `n₁, n₂` is a
setup condition for `n₁ℤ` being nonzero; the statements below remain meaningful for all `n₁ ∣ n₂`
and hence are stated without it.
-/

public section

namespace Ch6

/-- Example 6.4.15 (1): the natural map `ρ : ℤ ⟶ ℤ_{n₁}` is surjective. -/
theorem example_6_4_15_intMap_surjective (n₁ : ℕ) :
    Function.Surjective (Int.castAddHom (ZMod n₁)) :=
  sorry

/-- Example 6.4.15 (2): the kernel of the natural map `ρ : ℤ ⟶ ℤ_{n₁}` is `n₁ℤ`. -/
theorem example_6_4_15_intMap_ker (n₁ : ℕ) :
    (Int.castAddHom (ZMod n₁)).ker = AddSubgroup.zmultiples (n₁ : ℤ) :=
  sorry

/-- Example 6.4.15 (3): kernel membership of `a` is the divisibility condition `(n₁ : ℤ) ∣ a`. -/
theorem example_6_4_15_ker_mem_iff (n₁ : ℕ) (a : ℤ) :
    (a : ZMod n₁) = 0 ↔ (n₁ : ℤ) ∣ a :=
  sorry

/-- Example 6.4.15 (4): the induced map `ρ̄ : ℤ_{n₂} ⟶ ℤ_{n₁}` sends `[a]_{n₂}` to `[a]_{n₁}`. -/
theorem example_6_4_15_castHom_apply (n₁ n₂ : ℕ) (h : n₁ ∣ n₂) (a : ZMod n₂) :
    ZMod.castHom h (ZMod n₁) a = ZMod.cast a :=
  sorry

/-- Example 6.4.15 (5): the induced map `ρ̄ : ℤ_{n₂} ⟶ ℤ_{n₁}` is surjective. -/
theorem example_6_4_15_castHom_surjective (n₁ n₂ : ℕ) (h : n₁ ∣ n₂) :
    Function.Surjective (ZMod.castHom h (ZMod n₁)) :=
  sorry

-- Example 6.4.15: canonical owners used above.
#check ZMod.castHom
#check ZMod.castHom_apply
#check ZMod.castHom_surjective
#check ZMod.intCast_surjective
#check ZMod.intCast_zmod_eq_zero_iff_dvd
#check ZMod.ker_intCastAddHom

end Ch6
