/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotient maps into a ring homomorphism's range

For a ring homomorphism `ρ : R →+* R′` and a two-sided ideal `I` of `R` whose image lies in the
kernel of `ρ`, the induced ring homomorphism `R ⧸ I →+* Im ρ` is `RingHom.toRange ρ I h`. It is the
reusable bundled form of the induced map of the generalized first isomorphism theorem: its range is
all of `ρ.range`, and it is injective exactly when `I = RingHom.ker ρ`.

The map itself is concrete: it is `RingHom.rangeRestrict` applied to the quotient lift of `ρ`, whose
well-definedness obligation is the vanishing hypothesis `h` on the ideal `I`.
-/

public section

universe u v

namespace RingHom

variable {R : Type u} {R' : Type v} [Ring R] [Ring R']

/-- The kernel of `ρ : R →+* R′`, typed as an ideal of the domain `R`. -/
abbrev kerIdeal (ρ : R →+* R') : Ideal R := RingHom.ker ρ

/-- The quotient lift `R ⧸ I →+* R′` of `ρ` through a two-sided ideal `I` on which `ρ` vanishes. -/
noncomputable def quotientLift (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) : R ⧸ I →+* R' :=
  Ideal.Quotient.lift I ρ h

/-- The quotient lift of `ρ` has the same range as `ρ`: surjectivity of `Ideal.Quotient.mk`. -/
theorem quotientLift_range (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) :
    (quotientLift ρ I h).range = ρ.range :=
  sorry

/-- The induced ring homomorphism `R ⧸ I →+* Im ρ` for a two-sided ideal `I` of `R` on which `ρ`
vanishes, sending the coset of `a` to `ρ a` viewed in the range of `ρ`. The equality of ranges
witnesses that the range restriction is valued in `Im ρ`; it holds automatically. -/
noncomputable def toRange (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) (hrange : (quotientLift ρ I h).range = ρ.range) :
    R ⧸ I →+* ρ.range :=
  hrange ▸ (quotientLift ρ I h).rangeRestrict

/-- The induced map `RingHom.toRange ρ I h` sends the coset of `a` to `ρ a` in `Im ρ`. -/
theorem toRange_mk (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) (hrange : (quotientLift ρ I h).range = ρ.range) (a : R) :
    toRange ρ I h hrange (Ideal.Quotient.mk I a) = ρ.rangeRestrict a :=
  sorry

/-- Composition bridge: `RingHom.toRange ρ I h` factors the quotient map `R →+* R ⧸ I` through
`RingHom.rangeRestrict ρ`. -/
theorem toRange_comp_mk (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) (hrange : (quotientLift ρ I h).range = ρ.range) :
    (toRange ρ I h hrange).comp (Ideal.Quotient.mk I) = ρ.rangeRestrict :=
  sorry

/-- Injectivity criterion for the induced map into the range: `RingHom.toRange ρ I h` is injective
if and only if `I = Ker ρ`. -/
theorem toRange_injective_iff (ρ : R →+* R') (I : Ideal R) [I.IsTwoSided]
    (h : ∀ a : R, a ∈ I → ρ a = 0) (hrange : (quotientLift ρ I h).range = ρ.range) :
    Function.Injective (toRange ρ I h hrange) ↔ I = kerIdeal ρ :=
  sorry

/-- With `I := Ker ρ` the induced map of the generalized first isomorphism theorem is the canonical
first isomorphism `RingHom.quotientKerEquivRange ρ`. -/
theorem toRange_comp_quotientKerEquivRange (ρ : R →+* R') :
    toRange ρ (kerIdeal ρ) (fun a ha ↦ ha)
        (quotientLift_range ρ (kerIdeal ρ) (fun a ha ↦ ha)) =
      (RingHom.quotientKerEquivRange ρ).toRingHom :=
  sorry

end RingHom

end
