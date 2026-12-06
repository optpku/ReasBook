/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_7_6

/-!
# Remark 16.7.1: two proofs of Theorem 16.7.6

Following Theorem 16.7.6 (source `Theorem 16.16`: there are infinitely many monic irreducible
polynomials in `F[X]`), the source observes that if `F` is infinite the result holds because
there are infinitely many monic linear polynomials `X - C c` (`c : F`); in any case, one can
prove it by mimicking the proof of Theorem 1.11.

This file records only that observation as a thin bridge to the existing owner
`Polynomial.infinite_monic_irreducible`: the infinite family `c ↦ X - C c` of monic linear
polynomials (shown infinite here) is contained in the nonconstant monic irreducible set, so it
yields the imported infinitude statement. The Euclid-style mimicking of Theorem 1.11 is proof
advice in the source, not a separate asserted theorem, so it is not encoded here.
-/

open Polynomial

public section

/-- Remark 16.7.1: over an infinite field `F` there are infinitely many monic linear polynomials
`X - C c`. This is the source's explanation that Theorem 16.7.6 holds simply because of these
polynomials: their range is an infinite subset of the set of nonconstant monic irreducibles whose
infinitude is `Polynomial.infinite_monic_irreducible`. -/
theorem Polynomial.infinite_range_X_sub_C {F : Type u} [Field F] [Infinite F] :
    (Set.range fun c : F ↦ (X - C c : Polynomial F)).Infinite := sorry

/-- Companion to Remark 16.7.1: every monic linear polynomial `X - C c` over a field is a
nonconstant monic irreducible polynomial, so the family `c ↦ X - C c` lies inside the set whose
infinitude is `Polynomial.infinite_monic_irreducible`. -/
theorem Polynomial.mem_monic_irreducible_X_sub_C {F : Type u} [Field F] (c : F) :
    (X - C c : Polynomial F) ∈
      {p : Polynomial F | p.Monic ∧ Irreducible p ∧ 0 < p.natDegree} := sorry

end
