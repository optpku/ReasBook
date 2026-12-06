/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.GroupTheory.MultiplicationMap

/-!
# Example 6.4.4: the `m`-multiplication and `m`-power maps

Shoup, Example 6.38 (carried under this item's label `Example 6.4.4`). Let `G` be an abelian
group and `m : ℤ`. The map `ρ : G ⟶ G`, `a ↦ m • a`, is a group homomorphism, since
`ρ (a + b) = m • (a + b) = m • a + m • b = ρ a + ρ b`. Its image is the subgroup `mG`, its
kernel is `G{m}`, and it is called the `m`-multiplication map on `G`. If `G` is written
multiplicatively, the corresponding map sends `a` to `a ^ m`, is called the `m`-power map, and
its image is `G ^ m`.

The shared owner `ReasLib.multiplicationHom` is the bundled endomorphism, with its image and
kernel described by `ReasLib.multiplicationHom_image` and `ReasLib.multiplicationHom_ker`; the
multiplicative counterpart is `ReasLib.powerHom` with image `ReasLib.powerHom_image`.
-/

universe u

namespace Ch6

section Additive

variable (G : Type u) [AddCommGroup G]

/-
Example 6.4.4: multiplication by `m`, `a ↦ m • a`, is an additive group endomorphism `G →+ G`.
-/
#check (ReasLib.multiplicationHom G : ℤ → G →+ G)

end Additive

section Multiplicative

variable (G : Type u) [CommGroup G]

/-
Example 6.4.4: for `G` written multiplicatively, the `m`-power map `a ↦ a ^ m` is a group
endomorphism `G →* G`.
-/
#check (ReasLib.powerHom : ℤ → G →* G)

end Multiplicative

end Ch6
