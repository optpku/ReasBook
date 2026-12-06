/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Example 6.4.8: the integer multiples map of a fixed element is a homomorphism

Shoup, Example 6.42 (carried under this item's label `Example 6.4.8`): if `G` is an abelian group
and `a : G` is a fixed element, then the map `ρ : ℤ → G`, `z ↦ z • a` (the source's `z ↦ za`) is
a group homomorphism, because
`ρ (z + z') = (z + z') • a = z • a + z' • a = ρ z + ρ z'`.

Translation. The source's map is exactly the canonical bundled additive homomorphism
`zmultiplesHom G a : ℤ →+ G`, whose underlying function is `fun z ↦ z • a`. The apply lemma
`zmultiplesHom_apply` recovers the formula `ρ z = z • a`, and `map_add` is the displayed addition
law. This is a pure canonical reuse item, so the entry below is a labeled `#check` block rather
than a new declaration.
-/

public section

universe u

variable (G : Type u) [AddCommGroup G] (a : G) (z z' : ℤ)

/- Example 6.4.8: for an abelian group `G` and `a : G`,

* `zmultiplesHom G a : ℤ →+ G` is the bundled map `ρ` sending `z` to `z • a`;
* `zmultiplesHom_apply` states the source formula `ρ z = z • a`;
* `map_add` states the source addition law `ρ (z + z') = ρ z + ρ z'`, i.e.
  `(z + z') • a = z • a + z' • a`. -/
#check (zmultiplesHom G a : ℤ →+ G)
#check (zmultiplesHom_apply (β := G) a z : zmultiplesHom G a z = z • a)
#check ((zmultiplesHom G a).map_add z z' : zmultiplesHom G a (z + z') =
  zmultiplesHom G a z + zmultiplesHom G a z')

end
