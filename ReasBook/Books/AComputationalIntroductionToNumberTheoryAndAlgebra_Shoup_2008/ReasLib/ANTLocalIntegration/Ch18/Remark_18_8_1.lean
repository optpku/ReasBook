/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Theorem_7_2_5
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Remark 18.8.1: finite-field cardinalities

Shoup, §18.8, previews the finite-field theory of the chapter:

> every finite field must be of cardinality `p ^ w`, for some prime `p` and positive
> integer `w`; for every prime `p` and positive integer `w` there exists a finite field of
> cardinality `p ^ w`; and any two finite fields of the same cardinality are isomorphic.

The three clauses are recorded as atomic source-facing bridges to the canonical mathlib
owners `FiniteField.card`, `GaloisField`/`GaloisField.card`, and
`FiniteField.ringEquivOfCardEq`. Clause (1) cites the source's "Theorem 7.7", whose
repository entry is the typed `#check` of `FiniteField.card` in Theorem 7.2.5.
-/

public section

namespace Ch18

/-- Remark 18.8.1 (1). Every finite field `F` with characteristic `p` has cardinality
`p ^ w` for some positive integer `w`, and `p` is prime. -/
theorem finiteField_card_eq_primePow (F : Type u) [Field F] [Fintype F] (p : ℕ) [CharP F p] :
    ∃ w : ℕ+, Nat.Prime p ∧ Fintype.card F = p ^ (w : ℕ) :=
  sorry

/-- Remark 18.8.1 (2). For every prime `p` and positive integer `w` there exists a field
of cardinality `p ^ w`. -/
theorem exists_finiteField_card_eq_primePow (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ+) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, Fintype.card F = p ^ (w : ℕ) :=
  sorry

/-- Remark 18.8.1 (3). Any two finite fields of the same cardinality are isomorphic as
rings. -/
theorem nonempty_ringEquiv_of_card_eq (K K' : Type u) [Field K] [Fintype K] [Field K']
    [Fintype K'] (hKK' : Fintype.card K = Fintype.card K') :
    Nonempty (K ≃+* K') :=
  sorry

end Ch18

end

-- Canonical mathlib owners reused by Remark 18.8.1, and the cited chapter theorem.
#check @FiniteField.card
#check @GaloisField
#check @GaloisField.card
#check @FiniteField.ringEquivOfCardEq
