/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_6_PairwiseRelPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_4

/-!
# Definition 1.3.6: pairwise relatively prime families of integers

The source (Section 1.3, "Some consequences of unique factorization") defines a family
`{aᵢ}ᵢ₌₁ᵏ` of integers to be *pairwise relatively prime* if `gcd(aᵢ, aⱼ) = 1` for all indices
`i ≠ j`. It then observes two facts: a pairwise relatively prime family of length `k > 1` has
`gcd(a₁, …, a_k) = 1`; and the converse fails, since `gcd(a₁, …, a_k) = 1` need not force the family
to be pairwise relatively prime.

The family-level predicate `Int.IsPairwiseRelPrime`, its gcd-clause bridge
`Int.isPairwiseRelPrime_iff_gcd_eq_one`, and the observation on finite-family gcds
`Int.gcd_univ_eq_one_of_isPairwiseRelPrime` live in the directly importable foundation module
`Ch1.Definition_1_3_6_PairwiseRelPrime`. This file keeps the source-facing finite-family vocabulary
`{aᵢ}ᵢ₌₁ᵏ` (rendered as `a : Fin k → ℤ`), the length-`k > 1` specialization of that observation
(checked below), and the concrete counterexample
`Int.counterexampleFamily = (6, 10, 15)` refuting the converse. Here
`gcd(a₁, …, a_k)` is the normalized `Finset.gcd` of the term-level family
`fun i : Fin k ↦ a i` over `Finset.univ`.

The source writes `gcd(aᵢ, aⱼ) = 1` with the canonical nonnegative gcd, which is exactly mathlib's
`ℕ`-valued `Int.gcd` (`Int.gcd i j = Nat.gcd i.natAbs j.natAbs`, by `Int.gcd_def`), coerced to `ℤ`
only for the `Finset.gcd` layer.
-/

public section

namespace Int

/-- Definition 1.3.6 (1): the finite family `{aᵢ}ᵢ₌₁ᵏ`, rendered as `a : Fin k → ℤ`, is pairwise
relatively prime exactly when `gcd(aᵢ, aⱼ) = 1` for all distinct indices `i ≠ j`. This specializes
the family-level owner `Int.IsPairwiseRelPrime` to the source's `{aᵢ}ᵢ₌₁ᵏ` presentation; `Int.gcd`
is the `ℕ`-valued mathlib gcd, matching the source's canonical nonnegative gcd. -/
theorem isPairwiseRelPrime_fin_iff (k : ℕ) (a : Fin k → ℤ) :
    IsPairwiseRelPrime a ↔ ∀ i j : Fin k, i ≠ j → Int.gcd (a i) (a j) = 1 := sorry

/-- The concrete family `6, 10, 15` witnessing that the converse of the second observation of
Definition 1.3.6 fails: it has `gcd(6, 10, 15) = 1` while its members are pairwise not relatively
prime (`gcd(6, 10) = 2`, `gcd(6, 15) = 3`, `gcd(10, 15) = 5`). -/
def counterexampleFamily : Fin 3 → ℤ :=
  ![6, 10, 15]

/-- The concrete family `counterexampleFamily = (6, 10, 15)` satisfies the source's failed-converse
condition: `gcd(6, 10, 15) = 1`, while its members are pairwise not relatively prime
(`gcd(6, 10) = 2`, `gcd(6, 15) = 3`, `gcd(10, 15) = 5`). -/
theorem counterexampleFamily_spec :
    (Finset.univ : Finset (Fin 3)).gcd (fun i : Fin 3 ↦ counterexampleFamily i) = 1 ∧
      ¬ IsPairwiseRelPrime counterexampleFamily := sorry

/-- Definition 1.3.6 (3): the converse of observation (2) fails. There is a family
`a : Fin 3 → ℤ` with `gcd(a₁, a₂, a₃) = 1` that is not pairwise relatively prime; the witness is the
explicit family `Int.counterexampleFamily = (6, 10, 15)`. -/
theorem exists_gcd_eq_one_not_isPairwiseRelPrime :
    ∃ a : Fin 3 → ℤ,
      (Finset.univ : Finset (Fin 3)).gcd (fun i : Fin 3 ↦ a i) = 1 ∧ ¬ IsPairwiseRelPrime a :=
  ⟨counterexampleFamily, counterexampleFamily_spec⟩

/-- The book's implication is for families of more than one integer. -/
theorem gcd_one_of_pairwiseRelPrime {k : ℕ} (hk : 1 < k) (a : Fin k → ℤ)
    (h : IsPairwiseRelPrime a) : Finset.univ.gcd a = 1 := by
  apply gcd_univ_eq_one_of_isPairwiseRelPrime _ h
  simpa using hk

end Int

-- Canonical mathlib API underlying Definition 1.3.6: the family-level predicate `Pairwise`, the
-- `Set.Pairwise` finite-family layer, the canonical relatively-prime notion `IsRelPrime` and its
-- `IsCoprime`/gcd bridges, the finite gcd owner `Finset.gcd`, and the source-facing owner.
#check Function.onFun
#check Pairwise
#check Set.Pairwise
#check IsRelPrime
#check isRelPrime_iff_isCoprime
#check Int.isCoprime_iff_gcd_eq_one
#check Finset.gcd
#check Int.IsPairwiseRelPrime
#check Int.isPairwiseRelPrime_iff_gcd_eq_one
#check Int.gcd_univ_eq_one_of_isPairwiseRelPrime

end
