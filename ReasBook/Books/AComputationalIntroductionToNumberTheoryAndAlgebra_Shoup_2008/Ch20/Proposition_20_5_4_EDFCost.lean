/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Basic

/-!
# The equal-degree rank condition of Algorithm EDF

This module is a reusable foundation for `Ch20/Proposition_20_5_4.lean` (source Proposition 20.5.4,
Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.4.2 "Equal degree
factorization"). Algorithm EDF is run on a monic `f ∈ F[X]` of degree `ℓ > 0` that is the product
of `r := ℓ / k` distinct monic irreducibles `fᵢ`, each of degree `k`. The numerical content of that
input condition is owned here as the unbundled predicate `edfEqualDegreeRank`, together with the
arithmetic identity `r · k = ℓ` that makes the two running-time forms of the source the same
estimate.

The predicate records the *degree/rank* data (`0 < ℓ`, `0 < k`, `k ∣ ℓ`, `r = ℓ / k`) rather than
the polynomial carriers; the polynomial-level factorization is available in the sibling
`Ch20.Proposition_20_5_3_Splitting`, and no new bundle is introduced for this numeric constraint.
The identity `r · k = ℓ` is *derived* by `mul_eq_of_rank` rather than stored as a field, so the
predicate stays the minimal faithful encoding of the source's input condition.
-/

public section

namespace EdFComplexity

/-- The equal-degree rank condition of Algorithm EDF: `ℓ = k * r` with `0 < ℓ`, `0 < k`, and
`r = ℓ / k`. This is the numerical content of the source's input `f ∈ F[X]` monic of degree
`ℓ > 0` that is the product of `r := ℓ / k` distinct monic irreducibles of degree `k`; the
polynomial factorization itself is not carried by this predicate. -/
def edfEqualDegreeRank (ℓ k r : ℕ) : Prop :=
  0 < ℓ ∧ 0 < k ∧ k ∣ ℓ ∧ r = ℓ / k

/-- Characterisation of `edfEqualDegreeRank`: the rank condition holds exactly when `0 < ℓ`,
`0 < k`, `k ∣ ℓ`, and `r = ℓ / k`. Exposes the conjunction so later proofs can project the
individual conditions. -/
theorem edfEqualDegreeRank_iff (ℓ k r : ℕ) :
    edfEqualDegreeRank ℓ k r ↔ 0 < ℓ ∧ 0 < k ∧ k ∣ ℓ ∧ r = ℓ / k :=
  sorry

/-- The load-bearing identity behind the source's "or `O (ℓ³ len (q))`": under the equal-degree
rank condition the number `r` of distinct monic irreducible factors times the common factor degree
`k` is the total degree `ℓ`, i.e. `r · k = ℓ`. This is the source's `r := ℓ / k` rewritten for the
running-time bound `r k ℓ² len (q)`. -/
theorem mul_eq_of_rank (ℓ k r : ℕ) (h : edfEqualDegreeRank ℓ k r) :
    r * k = ℓ :=
  sorry

/-- The commuted form `k · r = ℓ` of `mul_eq_of_rank`, matching the factor order used by the
per-iteration cost `quickDirtyOps r k ℓ lenq`. -/
theorem mul_comm_of_rank (ℓ k r : ℕ) (h : edfEqualDegreeRank ℓ k r) :
    k * r = ℓ :=
  sorry

/-- Source-spec bridge to the factor-count presentation: under the equal-degree rank condition the
listed factor count `r` equals the degree-quotient `ℓ / k`, i.e. the source's `r := ℓ / k` for the
set `{f₁, …, f_r}` of distinct monic irreducibles of degree `k`. This exposes that clause directly
for downstream consumers that carry the factor set as data. -/
theorem card_of_edfRank (ℓ k r : ℕ) (h : edfEqualDegreeRank ℓ k r) :
    r = ℓ / k :=
  sorry

end EdFComplexity
