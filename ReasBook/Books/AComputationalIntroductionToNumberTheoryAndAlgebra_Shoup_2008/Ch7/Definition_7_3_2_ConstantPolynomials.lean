/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Constant polynomials: the subring of `R[X]` spanned by the coefficient embedding

Elements of the coefficient ring `R` are viewed as polynomials in `R[X]` through the canonical
ring homomorphism `Polynomial.C : R →+* R[X]`; the polynomials `Polynomial.C a` are by definition
the constant polynomials. This module bundles them as the range subring
`Polynomial.constantSubring R` of `R[X]` and records the membership, coefficient, and
isomorphism descriptions of that subring.
-/

public section

universe u

open Polynomial

namespace Polynomial

/-- The subring of `R[X]` consisting of the constant polynomials, namely the range of the
canonical coefficient homomorphism `Polynomial.C : R →+* R[X]`. -/
noncomputable def constantSubring (R : Type u) [CommRing R] : Subring R[X] :=
  (Polynomial.C : R →+* R[X]).range

/-- A polynomial lies in `constantSubring R` exactly when it is `Polynomial.C a` for some
coefficient `a : R`. -/
theorem mem_constantSubring {R : Type u} [CommRing R] {p : R[X]} :
    p ∈ constantSubring R ↔ ∃ a : R, Polynomial.C a = p :=
  sorry

/-- A polynomial lies in `constantSubring R` exactly when all of its positive-index coefficients
vanish. -/
theorem coeff_constantSubring_iff {R : Type u} [CommRing R] {p : R[X]} :
    p ∈ constantSubring R ↔ ∀ n : ℕ, n ≠ 0 → p.coeff n = 0 :=
  sorry

/-- The canonical ring isomorphism from `R` onto the constant polynomials in `R[X]`, obtained
from the injectivity of `Polynomial.C`. -/
noncomputable def constantSubringEquiv (R : Type u) [CommRing R] : R ≃+* constantSubring R :=
  (RingEquiv.ofBijective
    (RingHom.rangeRestrict (Polynomial.C : R →+* R[X]))
    ⟨fun _ _ h ↦ Polynomial.C_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩).trans
    (RingEquiv.subringCongr (rfl : constantSubring R = (Polynomial.C : R →+* R[X]).range))

/-- The equivalence `constantSubringEquiv R` sends `a : R` to `Polynomial.C a`. -/
theorem constantSubringEquiv_apply {R : Type u} [CommRing R] (a : R) :
    (constantSubringEquiv R a : R[X]) = Polynomial.C a :=
  sorry

end Polynomial

end
