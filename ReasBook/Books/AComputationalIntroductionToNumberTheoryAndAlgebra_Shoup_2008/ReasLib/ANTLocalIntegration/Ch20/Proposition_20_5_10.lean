/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Group.Hom.Basic

/-!
# The half-power image in the equal-degree factor fields (Proposition 20.5.10)

Source, §20.5 "The equal degree factorization algorithm": with `p > 2` the base field has `q = |F|`
elements and each `Eᵢ = F[X]/(fᵢ)` is an extension field of `F` of degree `k`. Each `Eᵢˣ` is cyclic
of order `q ^ k - 1`, hence the image of the `((q ^ k - 1)/2)`-power map on `Eᵢˣ` is `{±1}`.

The reusable content is stated for an arbitrary finite field `E` of odd cardinality
(`E := Eᵢ`, `Nat.card E = q ^ k`): the image of the `(Nat.card E / 2)`-power map on `Eˣ` is exactly
the two-element set `{1, -1}`.
-/

public section

namespace EdFComplexity

open Set

universe u

/-- Proposition 20.5.10: for a finite field `E` of odd cardinality, the image of the
`(Nat.card E / 2)`-power map on `Eˣ` is `{1, -1}`. Applied to `E = Eᵢ` with
`Nat.card Eᵢ = q ^ k`, this is the source statement that the image of the
`((q ^ k - 1)/2)`-power map on `Eᵢˣ` is `{±1}`. -/
theorem halfPowerImage (E : Type u) [Field E] [Finite E] (hodd : Odd (Nat.card E)) :
    Set.range (powMonoidHom (Nat.card E / 2) : Eˣ →* Eˣ) = {u : Eˣ | u = 1 ∨ u = -1} :=
  sorry

/-- Proposition 20.5.10 (membership form): a unit `u : Eˣ` in a finite field of odd cardinality
is a `(Nat.card E / 2)`-th power iff `u = 1` or `u = -1`. -/
theorem halfPowerImage_mem_iff (E : Type u) [Field E] [Finite E] (hodd : Odd (Nat.card E))
    (u : Eˣ) : u ∈ Set.range (powMonoidHom (Nat.card E / 2) : Eˣ →* Eˣ) ↔ u = 1 ∨ u = -1 :=
  sorry

/-- Proposition 20.5.10 in the source's notation: for `p > 2`, `q = |F|`, `Eᵢ` of degree `k` over
`F` (so `Nat.card Eᵢ = q ^ k`), the image of the `((q ^ k - 1)/2)`-power map on `Eᵢˣ` is
`{±1}`. -/
theorem halfPowerImage_card_pow (E : Type u) [Field E] [Finite E] (q k : ℕ)
    (hcard : Nat.card E = q ^ k) (hodd : Odd (Nat.card E)) :
    Set.range (powMonoidHom (Nat.card E / 2) : Eˣ →* Eˣ) = {u : Eˣ | u = 1 ∨ u = -1} :=
  sorry

end EdFComplexity

end
