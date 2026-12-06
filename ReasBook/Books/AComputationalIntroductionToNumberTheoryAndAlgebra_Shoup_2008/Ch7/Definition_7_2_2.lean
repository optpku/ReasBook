/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1

/-!
# Definition 7.2.2: integral domains

Shoup, §7.1.2 (source line ~10394):

> If `R` is non-trivial and has no zero divisors, then it is called an integral domain.

The data-free owner of the notion is mathlib's `IsDomain R : Prop`, a class extending
`IsCancelMulZero` and `Nontrivial`; it already carries exactly the source's two conditions and is
reused throughout this project (Definition 7.2.1, Remark 7.2.1, Example 7.2.11/7.2.16, Exercise
7.2.2). This item is the defining one, so it contributes the source-facing characterization
`IsDomain R ↔ Nontrivial R ∧ NoZeroDivisors R` together with the project's §7.1.2 element-level
vocabulary (`Ch7.IsZeroDivisor`) and a canonical `instance` exposing the two conditions as an
inferable class fact. All bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- **Definition 7.2.2**. Over a ring `R`, being an integral domain is exactly being non-trivial and
having no zero divisors: `IsDomain R ↔ Nontrivial R ∧ NoZeroDivisors R`. This is the source's
defining characterization, reusing mathlib's canonical owner `IsDomain` and its shipped
`isDomain_iff_noZeroDivisors_and_nontrivial`. -/
theorem definition_7_2_2_isDomain_iff {R : Type u} [Ring R] :
    IsDomain R ↔ Nontrivial R ∧ NoZeroDivisors R :=
  sorry

/-- Companion to Definition 7.2.2. The "has no zero divisors" clause in multiplicative-cancellation
form: for a semiring `R`, `IsDomain R ↔ IsCancelMulZero R ∧ Nontrivial R`, i.e. mathlib's shipped
`isDomain_iff_cancelMulZero_and_nontrivial`. This is the canonical split of the defining
conditions used by later domain arguments. -/
theorem definition_7_2_2_isDomain_iff_cancelMulZero {R : Type u} [Semiring R] :
    IsDomain R ↔ IsCancelMulZero R ∧ Nontrivial R :=
  sorry

/-- Companion to Definition 7.2.2. The "has no zero divisors" clause in the project's §7.1.2
vocabulary: a ring `R` has no zero divisors exactly when no non-zero element is a zero divisor,
`NoZeroDivisors R ↔ ∀ a : R, a ≠ 0 → ¬ IsZeroDivisor a`. This bridges mathlib's class predicate to
the element-level predicate `Ch7.IsZeroDivisor`. -/
theorem definition_7_2_2_noZeroDivisors_iff {R : Type u} [Ring R] :
    NoZeroDivisors R ↔ ∀ a : R, a ≠ 0 → ¬ IsZeroDivisor a :=
  sorry

/-- Companion to Definition 7.2.2. The elementwise form combining both defining clauses: over a
ring `R`, `IsDomain R ↔ Nontrivial R ∧ ∀ a : R, a ≠ 0 → ¬ IsZeroDivisor a`, i.e. `R` is an integral
domain exactly when it is non-trivial and has no zero divisor in the sense of §7.1.2. -/
theorem definition_7_2_2_isDomain_iff_not_isZeroDivisor {R : Type u} [Ring R] :
    IsDomain R ↔ Nontrivial R ∧ ∀ a : R, a ≠ 0 → ¬ IsZeroDivisor a :=
  sorry

/-- Companion to Definition 7.2.2 (canonical `instance`). A ring `R` that is non-trivial and has no
zero divisors is an integral domain. This exposes the defining implication as an inferable class
fact, so downstream items may keep taking `[IsDomain R]`. -/
instance definition_7_2_2_isDomain {R : Type u} [Ring R] [Nontrivial R] [NoZeroDivisors R] :
    IsDomain R :=
  (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨inferInstance, inferInstance⟩

end Ch7

end

-- Canonical mathlib owners reused by Definition 7.2.2 and the source-facing bridge companions.
#check @IsDomain
#check @NoZeroDivisors
#check @Nontrivial
#check @isDomain_iff_noZeroDivisors_and_nontrivial
#check @isDomain_iff_cancelMulZero_and_nontrivial
#check @eq_zero_or_eq_zero_of_mul_eq_zero
#check @not_subsingleton_iff_nontrivial
#check @Ch7.IsZeroDivisor
#check @Ch7.definition_7_2_2_isDomain_iff
#check @Ch7.definition_7_2_2_isDomain_iff_cancelMulZero
#check @Ch7.definition_7_2_2_noZeroDivisors_iff
#check @Ch7.definition_7_2_2_isDomain_iff_not_isZeroDivisor
#check @Ch7.definition_7_2_2_isDomain
