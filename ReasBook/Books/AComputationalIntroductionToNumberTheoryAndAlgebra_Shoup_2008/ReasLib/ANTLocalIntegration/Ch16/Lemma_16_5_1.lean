/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lemma 16.5.1

"A computational introduction to number theory and algebra", §16.2 (*The field of fractions of an
integral domain*), printed as `Lemma 16.8` in the source:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 445.





Mathlib owns this construction: for an integral domain `D` the set `S` is `D × nonZeroDivisors D`
(the pairs `(a, b)` with `b ≠ 0`), and the relation `a₁ * b₂ = a₂ * b₁` is precisely the equality of
the formal fractions `IsLocalization.mk' K a₁ b₁ = IsLocalization.mk' K a₂ b₂` in the fraction field
`K`, by `IsLocalization.mk'_eq_iff_eq'` (an equality of `algebraMap`-images, which reduces to the
cross-multiplication `a₁ * b₂ = a₂ * b₁` because `IsFractionRing.injective` lets us cancel the
injective structure map). The relation `fractionRel K` below is this canonical owner; the three
source clauses become the atoms `isFractionRing_fractionRel_refl` / `_symm` / `_trans`, and the
conclusion "hence `∼` is an equivalence relation" is packaged as the `Setoid` `fractionSetoid K`.
-/

@[expose] public section

namespace Ch16

universe u v

variable {D : Type u} [CommRing D]

/-- The relation `∼` of Shoup §16.2 on the set `S = D × nonZeroDivisors D` of formal fractions
`(a, b)` with `b ≠ 0_D`: the pairs `x, y` are related exactly when the formal fractions they encode
are equal in the fraction field `K`, i.e. `IsLocalization.mk' K x.1 x.2 = IsLocalization.mk' K y.1
y.2`. The condition `b ≠ 0_D` is carried by the subtype `nonZeroDivisors D`. -/
def fractionRel (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) : Prop :=
  IsLocalization.mk' K x.1 x.2 = IsLocalization.mk' K y.1 y.2

/-- The `_def` companion of `fractionRel`: the relation is the equality of the formal fractions
encoded by `IsLocalization.mk'`. -/
theorem fractionRel_def (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) :
    fractionRel K x y ↔
      IsLocalization.mk' K x.1 x.2 = IsLocalization.mk' K y.1 y.2 :=
  Iff.rfl

/-- Shoup §16.2, definition of `∼`: for `(a₁, b₁), (a₂, b₂) ∈ S`, `(a₁, b₁) ∼ (a₂, b₂)` if and only
if `a₁ * b₂ = a₂ * b₁`. This is the literal source relation on representatives of the two formal
fractions, obtained from `IsLocalization.mk'_eq_iff_eq'` by cancelling the injective structure map
`D → K`. -/
theorem fractionRel_iff (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) :
    fractionRel K x y ↔ x.1 * (y.2 : D) = y.1 * (x.2 : D) :=
  calc
    fractionRel K x y ↔
        algebraMap D K (x.1 * (y.2 : D)) = algebraMap D K (y.1 * (x.2 : D)) :=
      IsLocalization.mk'_eq_iff_eq'
    _ ↔ x.1 * (y.2 : D) = y.1 * (x.2 : D) := IsFractionRing.coe_inj

/-- Lemma 16.5.1 (1): for every `(a₁, b₁) ∈ S` one has `(a₁, b₁) ∼ (a₁, b₁)`, namely
`a₁ * b₁ = a₁ * b₁`. Reflexivity of `fractionRel K`. -/
theorem isFractionRing_fractionRel_refl (K : Type v) [CommRing K] [Algebra D K]
    [IsFractionRing D K] (x : D × nonZeroDivisors D) :
    fractionRel K x x := by
      exact (fractionRel_def K x x).2 rfl

/-- Lemma 16.5.1 (2): for `(a₁, b₁), (a₂, b₂) ∈ S`, if `(a₁, b₁) ∼ (a₂, b₂)`, i.e.
`a₁ * b₂ = a₂ * b₁`, then `(a₂, b₂) ∼ (a₁, b₁)`, i.e. `a₂ * b₁ = a₁ * b₂`. Symmetry of
`fractionRel K`. -/
theorem isFractionRing_fractionRel_symm (K : Type v) [CommRing K] [Algebra D K]
    [IsFractionRing D K] {x y : D × nonZeroDivisors D}
    (hxy : fractionRel K x y) : fractionRel K y x := by
      exact (fractionRel_def K y x).2 ((fractionRel_def K x y).1 hxy).symm

/-- Lemma 16.5.1 (3): for `(a₁, b₁), (a₂, b₂), (a₃, b₃) ∈ S`, if `(a₁, b₁) ∼ (a₂, b₂)` and
`(a₂, b₂) ∼ (a₃, b₃)`, i.e. `a₁ * b₂ = a₂ * b₁` and `a₂ * b₃ = a₃ * b₂`, then
`(a₁, b₁) ∼ (a₃, b₃)`, i.e. `a₁ * b₃ = a₃ * b₁`. This is Shoup's cancellation argument: multiply
`a₁ * b₂ = a₂ * b₁` by `b₃`, substitute `a₃ * b₂` for `a₂ * b₃`, and cancel the non-zero factor
`b₂` (an integral-domain cancellation). Transitivity of `fractionRel K`. -/
theorem isFractionRing_fractionRel_trans (K : Type v) [CommRing K] [Algebra D K]
    [IsFractionRing D K] {x y z : D × nonZeroDivisors D}
    (hxy : fractionRel K x y) (hyz : fractionRel K y z) :
    fractionRel K x z := by
      exact (fractionRel_def K x z).2
        (((fractionRel_def K x y).1 hxy).trans ((fractionRel_def K y z).1 hyz))

/-- Lemma 16.5.1: `∼` on the set `S` of formal fractions is an equivalence relation. The binary
relation `r` of this `Setoid` is `fractionRel K`; the three fields `refl`, `symm`, `trans` are the
source clauses `(1)`, `(2)`, `(3)`. -/
def fractionSetoid (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K] :
    Setoid (D × nonZeroDivisors D) where
  r := fractionRel K
  iseqv := ⟨fun x ↦ isFractionRing_fractionRel_refl K x,
    fun hxy ↦ isFractionRing_fractionRel_symm K hxy,
    fun hxy hyz ↦ isFractionRing_fractionRel_trans K hxy hyz⟩

/-- The binary relation underlying `fractionSetoid K` is `fractionRel K`. -/
theorem fractionSetoid_r (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) :
    (fractionSetoid K).r x y ↔ fractionRel K x y :=
  Iff.rfl

end Ch16

open Ch16 in
/-- Lemma 16.5.1, worked instance: over the canonical example `D = ℤ`, `K = ℚ` (Shoup's motivating
case of the field of fractions of `ℤ`), the source relation takes the literal cross-multiplication
form `(a₁, b₁) ∼ (a₂, b₂) ↔ a₁ * b₂ = a₂ * b₁`. -/
theorem Ch16.fractionRel_int_rat_iff (x y : ℤ × nonZeroDivisors ℤ) :
    fractionRel ℚ x y ↔ x.1 * (y.2 : ℤ) = y.1 * (x.2 : ℤ) :=
  fractionRel_iff ℚ x y

end

-- Canonical mathlib owners of the source's fraction relation and formal
-- fractions, reused directly by the declarations above.
#check @IsLocalization.mk'
#check @IsLocalization.mk'_eq_iff_eq'
#check @IsLocalization.mk'_eq_iff_eq
#check @IsLocalization.mk'_spec
#check @IsFractionRing.injective
#check @IsFractionRing.coe_inj
#check @IsLocalization.surj
