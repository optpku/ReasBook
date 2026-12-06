/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_5_16_Chain
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Exercise 7.5.16: maximal ideals via enumeration

Shoup, §7.3 Ideals and quotient rings (source Exercise 7.40).  A nontrivial finite ring has a
maximal ideal, and for a countably infinite ring with a bijective enumeration `a` the
ascending chain obtained by adjoining `a i R` while the ideal remains proper has a maximal
limit ideal.
-/

public section

noncomputable section

universe u

namespace Ch7

-- Exercise 7.5.16 (1). Source clause (a): every nontrivial finite commutative ring has a
-- maximal ideal. This is mathlib's `Ideal.exists_maximal`, which needs only
-- `[Semiring R] [Nontrivial R]`, hence covers the nontrivial finite commutative case.
#check @Ideal.exists_maximal

/-- **Exercise 7.5.16 (2)**. Source clause (b), first half of the hint: for a nontrivial
countable infinite ring `R` and an enumeration `a : ℕ ≃ R` of its elements, the limit ideal
`I = ⋃ i, I i` is proper, `I ≠ R`. -/
theorem exercise_7_5_16_proper_ideal (R : Type u) [CommRing R] [Nontrivial R]
    [Countable R] [Infinite R] (a : ℕ ≃ R) :
    exercise_7_5_16_ideal a ≠ ⊤ :=
  sorry

/-- **Exercise 7.5.16 (3)**. Source clause (b), main conclusion: for a nontrivial countable
infinite ring `R` and an enumeration `a : ℕ ≃ R` of its elements, the limit ideal
`I = ⋃ i, I i` is a maximal ideal of `R`. -/
theorem exercise_7_5_16_maximal (R : Type u) [CommRing R] [Nontrivial R] [Countable R] [Infinite R]
    (a : ℕ ≃ R) :
    (exercise_7_5_16_ideal a).IsMaximal :=
  sorry

/-- **Exercise 7.5.16 (4)**. Source clause (b), second half of the hint: for the limit ideal
`I` of a chain built from an enumeration `a : ℕ ≃ R` of a countable infinite ring, there is
no `i` for which
`I < I + a i R < R`, i.e. there is no `i` with both
`exercise_7_5_16_ideal a < exercise_7_5_16_ideal a ⊔ Ideal.span {a i}` and
`exercise_7_5_16_ideal a ⊔ Ideal.span {a i} < ⊤`. -/
theorem exercise_7_5_16_ascent_exhausted (R : Type u) [CommRing R] [Nontrivial R]
    [Countable R] [Infinite R] (a : ℕ ≃ R) (i : ℕ) :
    ¬ (exercise_7_5_16_ideal a < exercise_7_5_16_ideal a ⊔ Ideal.span {a i} ∧
      exercise_7_5_16_ideal a ⊔ Ideal.span {a i} < ⊤) :=
  sorry

theorem exercise_7_5_16_finite_case (R : Type u) [CommRing R] [Nontrivial R] [Finite R] :
    ∃ M : Ideal R, M.IsMaximal := by
  sorry

end Ch7

end
