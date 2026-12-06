/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_2_13_FunctionRing

/-!
# Exercise 7.2.13: the ring of real-valued functions and its continuous subring

Shoup, Exercise 7.15 (§7 Rings): consider the ring `Map(ℝ, ℝ)` of all functions `f : ℝ → ℝ`
with addition and multiplication defined pointwise.

* (a) `Map(ℝ, ℝ)` is not an integral domain, and `Map(ℝ, ℝ)∗` consists of those functions
  that never vanish.
* (b) If `a ∣ b` and `b ∣ a`, then `a * r = b` for some unit `r ∈ Map(ℝ, ℝ)∗`.
* (c) The subset `𝒞` of continuous functions is a subring of `Map(ℝ, ℝ)`, and every unit of
  `𝒞` is either everywhere positive or everywhere negative.
* (d) There exist `a, b ∈ 𝒞` with `a ∣ b` and `b ∣ a` in the ring `𝒞`, yet no unit `r ∈ 𝒞∗`
  satisfies `a * r = b`; concretely, `Real.sin` and `2 * Real.sin` form such a pair.

The full function ring is mathlib's `(ℝ → ℝ)` with the pointwise instances, its units are
`IsUnit`, the data-free non-domain predicate is `IsDomain`, and `𝒞` is the bundled
`continuousSubring ℝ ℝ : Subring (ℝ → ℝ)` whose carrier is `{f | Continuous f}`.
The reusable unit classification lives in `Ch7.Exercise_7_2_13_FunctionRing`; the labeled
declarations below are the source-facing surface for the four clauses.
-/

public section

namespace Ch7

/-- Exercise 7.2.13 (1): the ring `Map(ℝ, ℝ)` of all real-valued functions with pointwise
operations is not an integral domain, stated through mathlib's data-free `IsDomain` predicate on
the concrete function carrier `ℝ → ℝ`. -/
theorem exercise_7_2_13_not_isDomain : ¬ IsDomain (ℝ → ℝ) :=
  sorry

/-- Exercise 7.2.13 (2): the unit group `Map(ℝ, ℝ)∗` consists of exactly those functions that
never vanish, i.e. `f` is a unit of `(ℝ → ℝ)` if and only if `f x ≠ 0` for every `x ∈ ℝ`.
This is the source-facing `_iff` form of the reusable classification
`functionRing_isUnit_iff_forall_ne_zero`. -/
theorem exercise_7_2_13_isUnit_iff_forall_ne_zero (f : ℝ → ℝ) : IsUnit f ↔ ∀ x, f x ≠ 0 :=
  functionRing_isUnit_iff_forall_ne_zero ℝ f

/-- Exercise 7.2.13 (3): for `a, b ∈ Map(ℝ, ℝ)`, if `a ∣ b` and `b ∣ a` then `a * r = b` for
some unit `r ∈ Map(ℝ, ℝ)∗`. This is the source's existential-unit form of the divisibility
conclusion, matching Shoup's phrasing `a r = b` with `r` a nonvanishing function. -/
theorem exercise_7_2_13_dvd_dvd_exists_unit_mul (a b : ℝ → ℝ) (hab : a ∣ b) (hba : b ∣ a) :
    ∃ r : ℝ → ℝ, IsUnit r ∧ a * r = b :=
  sorry

/-- Exercise 7.2.13 (4), membership: a function lies in the subset `𝒞` of continuous functions
of `Map(ℝ, ℝ)` exactly when it is continuous. The subset `𝒞` is mathlib's bundled owner
`continuousSubring ℝ ℝ : Subring (ℝ → ℝ)`. -/
theorem exercise_7_2_13_continuous_mem_iff (f : ℝ → ℝ) :
    f ∈ continuousSubring ℝ ℝ ↔ Continuous f :=
  sorry

/-- Exercise 7.2.13 (5): every unit of the subring `𝒞` of continuous functions is either
everywhere positive or everywhere negative. Unit-hood is taken in the bundled ring
`continuousSubring ℝ ℝ`, and elements are viewed in the ambient ring `ℝ → ℝ` by the canonical
coercion. -/
theorem exercise_7_2_13_continuous_unit_pos_or_neg (f : continuousSubring ℝ ℝ)
    (hf : IsUnit f) :
    (∀ x, (f : ℝ → ℝ) x > 0) ∨ ∀ x, (f : ℝ → ℝ) x < 0 :=
  continuousSubring_isUnit_pos_or_neg ℝ f hf

/-- Two functions agree up to a sign on the two nonzero tails. -/
noncomputable def exercise_7_2_13_a : continuousSubring ℝ ℝ :=
  ⟨fun x ↦ max (x - 1) 0 + max (-x - 1) 0, by change Continuous _; fun_prop⟩

noncomputable def exercise_7_2_13_b : continuousSubring ℝ ℝ :=
  ⟨fun x ↦ max (x - 1) 0 - max (-x - 1) 0, by change Continuous _; fun_prop⟩

noncomputable def exercise_7_2_13_signRamp : continuousSubring ℝ ℝ :=
  ⟨fun x ↦ min 1 (max (-1) x), by change Continuous _; fun_prop⟩

theorem exercise_7_2_13_mutual_factors :
    exercise_7_2_13_a * exercise_7_2_13_signRamp = exercise_7_2_13_b ∧
    exercise_7_2_13_b * exercise_7_2_13_signRamp = exercise_7_2_13_a := by
  sorry

theorem exercise_7_2_13_no_unit_factor :
    ¬ ∃ r : continuousSubring ℝ ℝ,
      IsUnit r ∧ exercise_7_2_13_a * r = exercise_7_2_13_b := by
  sorry

theorem exercise_7_2_13_exists_dvd_dvd_not_unit_mul :
    ∃ a b : continuousSubring ℝ ℝ,
      a ∣ b ∧ b ∣ a ∧ ¬ ∃ r : continuousSubring ℝ ℝ, IsUnit r ∧ a * r = b :=
  ⟨exercise_7_2_13_a, exercise_7_2_13_b,
    ⟨exercise_7_2_13_signRamp, exercise_7_2_13_mutual_factors.1.symm⟩,
    ⟨exercise_7_2_13_signRamp, exercise_7_2_13_mutual_factors.2.symm⟩,
    exercise_7_2_13_no_unit_factor⟩

end Ch7

end
