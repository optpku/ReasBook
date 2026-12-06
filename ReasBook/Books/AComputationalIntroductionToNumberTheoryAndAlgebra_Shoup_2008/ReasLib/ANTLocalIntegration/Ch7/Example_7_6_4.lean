/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Example 7.6.4: polynomial evaluation and the subring `R[α]`

Shoup's Example 7.6.4: for a subring `R` of a commutative ring `E` and `α ∈ E`, the polynomial
evaluation map `ρ : R[X] → E`, `g ↦ g(α)`, is a ring homomorphism; its image consists of all
polynomial expressions in `α` with coefficients in `R` and is denoted `R[α]`; this image is a
subring of `E` containing `α` and all of `R`, and is the smallest such subring of `E`.

The inclusion `R ⊆ E` is modeled by an `Algebra R E` instance, as in the rest of the chapter. The
evaluation map is the bundled algebra homomorphism `Polynomial.aeval α`, whose range packaging
records the homomorphism laws; `example_7_6_4_eval_formula` records the explicit formula
`g(α) = eval₂ (algebraMap R E) α g`. The subring `R[α]` is the canonical smallest-subalgebra owner
`Algebra.adjoin R {α}`; the range identity `example_7_6_4_range` records the source's "image of `ρ`"
description.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

open Polynomial

/-- Example 7.6.4. The polynomial evaluation map `ρ : R[X] → E`, `g ↦ g(α)`, packaged as the
`R`-algebra homomorphism `Polynomial.aeval α`. -/
noncomputable def example_7_6_4_eval (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) : Polynomial R →ₐ[R] E :=
  Polynomial.aeval alpha

/-- Example 7.6.4. For `g ∈ R[X]`, the source map `ρ` evaluates at `α` via the polynomial formula
`ρ g = g(α) = ∑ₙ (algebraMap R E (g.coeff n)) · αⁿ`, expressed as `Polynomial.eval₂`. -/
theorem example_7_6_4_eval_formula (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) (g : Polynomial R) :
    example_7_6_4_eval R E alpha g = Polynomial.eval₂ (algebraMap R E) alpha g :=
  sorry

/-- Example 7.6.4. The evaluation map `ρ : R[X] → E`, `g ↦ g(α)`, is a ring homomorphism. -/
theorem example_7_6_4_ringHom (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) :
    ((example_7_6_4_eval R E alpha : Polynomial R →ₐ[R] E) : Polynomial R →+* E) =
      Polynomial.eval₂RingHom' (algebraMap R E) alpha (fun a ↦ Algebra.commutes a alpha) :=
  sorry

/-- Example 7.6.4. The ring homomorphism `ρ : R[X] → E` extends the coefficient inclusion
`R → E`: `ρ (C r) = algebraMap R E r`. -/
theorem example_7_6_4_ringHom_C (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) (r : R) :
    ((example_7_6_4_eval R E alpha : Polynomial R →ₐ[R] E) : Polynomial R →+* E)
        (Polynomial.C r) = algebraMap R E r :=
  sorry

/-- Example 7.6.4. The image of `ρ` is `R[α]`: the range of evaluation at `α` is the smallest
`R`-subalgebra of `E` containing `α`, i.e. `Algebra.adjoin R {α}`. -/
theorem example_7_6_4_range (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) :
    (example_7_6_4_eval R E alpha).range = Algebra.adjoin R ({alpha} : Set E) :=
  sorry

/-- Example 7.6.4. The image `R[α]` contains `α`. -/
theorem example_7_6_4_alpha_mem (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) : alpha ∈ Algebra.adjoin R ({alpha} : Set E) :=
  sorry

/-- Example 7.6.4. The image `R[α]` contains all of `R`, i.e. every coefficient
`algebraMap R E r` lies in `R[α]`. -/
theorem example_7_6_4_coefficients_mem (R E : Type u) [CommRing R] [CommRing E]
    [Algebra R E] (alpha : E) (r : R) :
    algebraMap R E r ∈ Algebra.adjoin R ({alpha} : Set E) :=
  sorry

/-- Example 7.6.4. Each evaluated polynomial `g(α)` lies in `R[α]`. -/
theorem example_7_6_4_eval_mem (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) (g : Polynomial R) :
    Polynomial.aeval alpha g ∈ Algebra.adjoin R ({alpha} : Set E) :=
  sorry

/-- Example 7.6.4. `R[α]` is the smallest subring of `E` containing `α` and `R`: any
`R`-subalgebra `S` of `E` containing `α` contains `R[α]`. -/
theorem example_7_6_4_minimal (R E : Type u) [CommRing R] [CommRing E] [Algebra R E]
    (alpha : E) {S : Subalgebra R E} (hS : alpha ∈ S) :
    Algebra.adjoin R ({alpha} : Set E) ≤ S :=
  sorry

end Ch7

end
