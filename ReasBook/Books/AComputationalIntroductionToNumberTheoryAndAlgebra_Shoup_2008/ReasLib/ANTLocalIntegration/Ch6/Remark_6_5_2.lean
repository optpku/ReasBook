/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Remark 6.5.2: the trivial-kernel case of the cyclic-group classification

Shoup, §6.5 Cyclic groups (carried under this item's label `Remark 6.5.2`). In the classification
of cyclic groups, `G` is a cyclic abelian group with generator `a`, and `ρ : ℤ → G` is the map
`z ↦ za` of Example 6.4.8. The remark treats the first case:

> Case 1: `Ker ρ = { 0 }`. In this case, `ρ` is an isomorphism of `ℤ` with `G`.

Translation. The source map `ρ` is the canonical additive homomorphism `zmultiplesHom G g`, and
"`a` generates `G`" is the subgroup condition `AddSubgroup.zmultiples g = ⊤`. The source's `Ker ρ`
is the subgroup `((zmultiplesHom G g).ker : AddSubgroup ℤ)`; its vanishing is expressed as
`ker = ⊥`. The source's "isomorphism of `ℤ` with `G`" is the bundled additive
equivalence `ℤ ≃+ G`, identified with `ρ` pointwise by `n ↦ n • g`. Since `g` generates `G`,
`ρ` is surjective; in Case 1 the trivial kernel `ker = ⊥` makes `ρ` injective, so it gives the
equivalence through mathlib's `AddEquiv.ofBijective`. The converse direction of the
classification is not the content of this remark and is not claimed.
-/

public section

universe u

namespace Ch6

/-- If `g` generates `G` and the integer-multiple map has trivial kernel, it is bijective. -/
theorem zmultiplesHom_bijective_of_generator {G : Type u} [AddGroup G] {g : G}
    (hg : AddSubgroup.zmultiples g = ⊤) (hker : (zmultiplesHom G g).ker = ⊥) :
    Function.Bijective (zmultiplesHom G g) := sorry

/-- Remark 6.5.2: for an additive group `G` with generator `g`
(`AddSubgroup.zmultiples g = ⊤`), the source map `ρ = zmultiplesHom G g : ℤ →+ G`, `n ↦ n • g`,
is an isomorphism of `ℤ` with `G`: the bundled additive equivalence `ℤ ≃+ G` sending `n` to
`n • g`. The trivial kernel gives injectivity, and the generator gives surjectivity. -/
noncomputable def zmultiplesHom_addEquiv {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (hker : (zmultiplesHom G g).ker = ⊥) : ℤ ≃+ G :=
  AddEquiv.ofBijective (zmultiplesHom G g) (zmultiplesHom_bijective_of_generator hg hker)

/-- Remark 6.5.2: the equivalence `zmultiplesHom_addEquiv g hg hker` is the source map `ρ`, sending
`n : ℤ` to `n • g`. -/
theorem zmultiplesHom_addEquiv_apply {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (hker : (zmultiplesHom G g).ker = ⊥) (n : ℤ) :
    zmultiplesHom_addEquiv g hg hker n = n • g := sorry

/-- Remark 6.5.2: in Case 1 of the classification of cyclic groups, with
`(zmultiplesHom G g).ker = ⊥` (the source's `Ker ρ = {0}`) and `g` generating `G`, the
equivalence `zmultiplesHom_addEquiv g hg hker` has underlying additive homomorphism exactly the source
map `ρ = zmultiplesHom G g`. -/
theorem zmultiplesHom_ker_bot_addEquiv {G : Type u} [AddGroup G] (g : G)
    (hg : AddSubgroup.zmultiples g = ⊤) (hker : (zmultiplesHom G g).ker = ⊥) :
    (zmultiplesHom_addEquiv g hg hker).toAddMonoidHom = zmultiplesHom G g := sorry

end Ch6

end
