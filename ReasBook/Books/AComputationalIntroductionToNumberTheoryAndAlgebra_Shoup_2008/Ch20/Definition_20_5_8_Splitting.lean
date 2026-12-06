/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# The `p > 2` splitting polynomial `Mₖ = X ^ ((qᵏ - 1) / 2) - 1`

Reusable foundation for `Ch20/Definition_20_5_8.lean` (source Definition/equation (20.5) of §20.4.2
"Factoring polynomials: the Cantor–Zassenhaus algorithm", Shoup, *A Computational Introduction to
Number Theory and Algebra*).

Setup (source §20.4.2). `F` is a finite field of odd characteristic `p > 2` and order `q = |F|`
(so `q` is odd), `E := F[X]/(f)` for a monic square-free `f ∈ F[X]`, and `θ : E → F^r` reduces a
residue class modulo the monic irreducible factors `fᵢ` of `f`. For the `p > 2` variant of
Algorithm EDF the source replaces the `p = 2` polynomial `Σ_{j<k} X ^ (2 ^ j)` by

`Mₖ := X ^ ((qᵏ - 1) / 2) - 1 ∈ F[X]`. (20.5)

Since `q` is odd the exponent `(qᵏ - 1) / 2` is an integer, and `Mₖ (α) ∈ {0, -1, -2}` for
`α ∈ E`; its gcd with `f` splits the equal-degree factors exactly as in the `p = 2` case.

This module owns the concrete polynomial `Mₖ` as observable data:
`EdFComplexity.splittingPoly R q k` is the term `X ^ ((q ^ k - 1) / 2) - 1` over an arbitrary
coefficient `CommRing R`, together with
companion API exposing its defining formula (`splittingPoly_def`), its value on an element
(`splittingPoly_eval`, the source's `Mₖ (α)`), its image under a coefficient ring homomorphism
(`splittingPoly_map`, the transport `θ`/CRT uses), and its degree (`natDegree_splittingPoly`). The
standing hypothesis `p > 2` pinning down that `q` is odd is ambient source context rather than a
field of the polynomial, so it is recorded here in the documentation.
-/

open Polynomial

@[expose] public section

namespace EdFComplexity

/-- Definition 20.5.8 (equation (20.5)): under the assumption `p > 2`, with `q = |F|` odd, the
splitting polynomial `Mₖ := X ^ ((qᵏ - 1) / 2) - 1 ∈ F[X]`.

The exponent `(q ^ k - 1) / 2` is the source's `(qᵏ - 1) / 2`; because `q` is odd this is the
usual integer value of that half. The coefficients may live in any `CommRing R` (the source takes
`R := F`). -/
noncomputable def splittingPoly (R : Type u) [CommRing R] (q k : ℕ) : R[X] :=
  X ^ ((q ^ k - 1) / 2) - 1

/-- The defining formula of `Mₖ`: `EdFComplexity.splittingPoly R q k` is literally
`X ^ ((q ^ k - 1) / 2) - 1`. -/
theorem splittingPoly_def (R : Type u) [CommRing R] (q k : ℕ) :
    (splittingPoly R q k : R[X]) = X ^ ((q ^ k - 1) / 2) - 1 :=
  sorry

/-- The value of `Mₖ` at `x ∈ R`: `Mₖ (x) = x ^ ((q ^ k - 1) / 2) - 1`. This is the source's
`Mₖ (α)` for a residue class `α ∈ E = F[X]/(f)`, and (for `q` odd, `α ≠ 0`)
`Mₖ (α) ∈ {0, -1, -2}`. -/
theorem splittingPoly_eval (R : Type u) [CommRing R] (q k : ℕ) (x : R) :
    (splittingPoly R q k).eval x = x ^ ((q ^ k - 1) / 2) - 1 :=
  sorry

/-- Functoriality of `Mₖ`: any coefficient ring homomorphism `f : R →+* S` sends
`EdFComplexity.splittingPoly R q k` to `EdFComplexity.splittingPoly S q k`, since `Polynomial.map f`
commutes with `X`, powers, and `1`. This is the transport used when `Mₖ` is read modulo an
irreducible factor or under a Chinese-remainder isomorphism. -/
theorem splittingPoly_map (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) (q k : ℕ) :
    (splittingPoly R q k).map f = splittingPoly S q k :=
  sorry

/-- The degree of `Mₖ` is its exponent: for a nonzero exponent `(q ^ k - 1) / 2`,
`(splittingPoly R q k).natDegree = (q ^ k - 1) / 2`. This is the source's `deg Mₖ = (qᵏ - 1) / 2`,
used in the operation-count analysis of Algorithm EDF. -/
theorem natDegree_splittingPoly (R : Type u) [CommRing R] [Nontrivial R] (q k : ℕ)
    (h : (q ^ k - 1) / 2 ≠ 0) :
    (splittingPoly R q k).natDegree = (q ^ k - 1) / 2 :=
  sorry

end EdFComplexity
