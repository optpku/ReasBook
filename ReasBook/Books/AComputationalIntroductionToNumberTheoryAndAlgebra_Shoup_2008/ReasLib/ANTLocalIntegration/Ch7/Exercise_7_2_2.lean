/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_2_2

/-!
# Exercise 7.2.2: a ring in which cancellation holds in general is an integral domain

Shoup, §7.1.2, Exercise 7.4 (carried under this item's label `Exercise 7.2.2`): suppose `R` is a
non-trivial commutative ring with unity (Shoup, Definition 7.1) in which the cancellation law holds
in general, i.e. for all `a b c ∈ R` with
`a ≠ 0`, `a * b = a * c` implies `b = c`; then `R` is an integral domain.

Translation: the source's "integral domain" is mathlib's data-free predicate `IsDomain R`, which
already bundles non-triviality. Its zero-divisor content is the cancellation condition: the
one-sided hypothesis of the exercise is exactly the left half of mathlib's `IsCancelMulZero` mixin
(`IsLeftCancelMulZero.mul_left_cancel_of_ne_zero`), and the canonical characterization
`isDomain_iff_cancelMulZero_and_nontrivial` splits `IsDomain R` into `IsCancelMulZero R` and
`Nontrivial R`, the two hypotheses the source names. The main theorem below states the exercise
verbatim with the one-sided cancellation law as an explicit hypothesis, and
`exercise_7_2_2_isDomain_iff_cancellation_and_nontrivial` records the two-hypothesis form.
-/

public section

namespace Ch7

universe u

/-- Exercise 7.2.2 (1): if `R` is a non-trivial ring in which the cancellation law holds in
general — for all `a b c ∈ R`, `a ≠ 0` and `a * b = a * c` imply `b = c` — then `R` is an
integral domain. The hypothesis is the source's one-sided general cancellation law and the
conclusion is mathlib's `IsDomain R`, which already contains the source's "non-trivial" clause. -/
theorem exercise_7_2_2_cancellation_implies_isDomain {R : Type u} [CommRing R] [Nontrivial R]
    (h : ∀ a b c : R, a ≠ 0 → a * b = a * c → b = c) : IsDomain R :=
  sorry

/-- Exercise 7.2.2 (2), canonical-owner form: the source's hypothesis "`R` is a non-trivial ring
in which the cancellation law holds in general" is exactly mathlib's
`IsCancelMulZero R ∧ Nontrivial R`,
the right-hand side of `isDomain_iff_cancelMulZero_and_nontrivial`; this companion feeds that
canonical pair into the exercise's conclusion `IsDomain R`. -/
theorem exercise_7_2_2_cancelMulZero_and_nontrivial_implies_isDomain {R : Type u} [CommRing R]
    (h : IsCancelMulZero R ∧ Nontrivial R) : IsDomain R :=
  sorry

/-- Exercise 7.2.2 (3), source-hypothesis form: `R` is an integral domain exactly when `R` is
non-trivial and the cancellation law holds in general — for all `a b c ∈ R`, `a ≠ 0` and
`a * b = a * c` imply `b = c` — matching the two clauses the source states before concluding that
`R` is an integral domain. -/
theorem exercise_7_2_2_isDomain_iff_cancellation_and_nontrivial {R : Type u} [CommRing R] :
    IsDomain R ↔ (∀ a b c : R, a ≠ 0 → a * b = a * c → b = c) ∧ Nontrivial R :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.2.2, plus the source-facing bridge declarations.
#check @IsDomain
#check @isDomain_iff_cancelMulZero_and_nontrivial
#check @IsLeftCancelMulZero
#check @mul_left_cancel₀
#check @IsCancelMulZero
#check @Ch7.exercise_7_2_2_cancellation_implies_isDomain
#check @Ch7.exercise_7_2_2_cancelMulZero_and_nontrivial_implies_isDomain
#check @Ch7.exercise_7_2_2_isDomain_iff_cancellation_and_nontrivial
