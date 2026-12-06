/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.ZMod

/-!
# Example 7.6.3: the natural map `ℤ → ℤₙ`

For a positive integer `n`, the natural map from `ℤ` to `ℤₙ = ZMod n` sends `a ∈ ℤ` to the residue
class `[a]ₙ`. It is a surjective ring homomorphism whose kernel is `nℤ`.

The map is mathlib's canonical bundled homomorphism `Int.castRingHom (ZMod n) : ℤ →+* ZMod n`; its
application to `a` is the cast `(a : ZMod n)` (`Int.coe_castRingHom`). Surjectivity is
`ZMod.intCast_surjective` and the kernel identity is `ZMod.ker_intCastRingHom`; both mathlib facts
hold for every `n : ℕ`, so the statements below carry no positivity hypothesis. All theorem bodies
are `:= sorry` at the statement stage.
-/

@[expose] public section

#check @Int.castRingHom
#check @ZMod.intCast_surjective
#check @ZMod.ker_intCastRingHom
#check @Int.coe_castRingHom

namespace Ch7

/-- The natural map `ℤ → ℤₙ`, realized as the bundled ring homomorphism
`Int.castRingHom (ZMod n)`, is surjective: every element of `ZMod n` is a residue class `[a]ₙ`. -/
theorem intCastRingHom_surjective (n : ℕ) :
    Function.Surjective (Int.castRingHom (ZMod n)) :=
  sorry

/-- The kernel of the natural map `ℤ → ℤₙ` is the principal ideal `nℤ = Ideal.span {n}` of `ℤ`. -/
theorem ker_intCastRingHom_eq_span (n : ℕ) :
    RingHom.ker (Int.castRingHom (ZMod n)) = Ideal.span ({(n : ℤ)} : Set ℤ) :=
  sorry

/-- An integer `a` lies in the kernel of the natural map `ℤ → ℤₙ`, i.e. in `nℤ`, if and only if
`n` divides `a`. -/
theorem mem_ker_intCastRingHom_iff (n : ℕ) (a : ℤ) :
    a ∈ RingHom.ker (Int.castRingHom (ZMod n)) ↔ (n : ℤ) ∣ a :=
  sorry

end Ch7
