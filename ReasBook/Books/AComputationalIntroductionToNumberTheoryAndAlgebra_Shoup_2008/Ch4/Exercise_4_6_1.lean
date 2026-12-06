/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_6_2

/-!
# Exercise 4.6.1 (source §4.6, closing prose sentence of Theorem 4.9)

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 110.



This sentence introduces no new mathematical claim; it is a usage/pointer remark about the two
clauses of source Theorem 4.9. Both clauses are already owned in the `RationalReconstruction`
namespace:

* part (ii), the common-multiple/ratio clause under `n > 2 r* t*`, is
  `RationalReconstruction.reconstruction` (the quotient `r / t = r' / t'` follows from the common
  scale);
* part (i), the by-product denominator bound `0 < |t'| ≤ t*`, is
  `RationalReconstruction.tDenomBound`.

The labeled `#check` block below pins the two canonical owners named by the sentence, with their
complete expected types: clause (i) `RationalReconstruction.tDenomBound` and clause (ii)
`RationalReconstruction.reconstruction`. Both clauses are stated over the `ReconstructionState`
carrier, whose fields `S.hb_pos` and `S.hb_lt` record `0 < b < n`, so the source's `b = 0` case is
excluded by the carrier; the side conditions `0 < r*` and `r* < n` come from the threshold
certificate `IsEeaThreshold`.
-/

/-
Exercise 4.6.1 (source §4.6, closing sentence of Theorem 4.9): in the text only part (ii) of
Theorem 4.9 is used directly, while part (i) has applications as well (see Exercise 4.18).
Part (i) `0 < |t'| ≤ t*` is clause (i); part (ii), the common non-zero integer multiple of the
by-product `(r j, s j, t j)` under `n > 2 r* t*`, is clause (ii).
-/
#check (RationalReconstruction.tDenomBound :
  ∀ {n b : ℕ} (S : ReconstructionState n b), RationalReconstruction.IsEeaTable S →
    ∀ {r s t rStar tStar : ℤ} {j : ℕ},
    0 < tStar → RationalReconstruction.IsEeaThreshold S rStar j →
      r = (n : ℤ) * s + (b : ℤ) * t → r.natAbs ≤ rStar → 0 < t.natAbs →
        t.natAbs ≤ tStar → 0 < (S.t j).natAbs ∧ (S.t j).natAbs ≤ tStar)

#check (RationalReconstruction.tDenomBound_pos :
  ∀ {n b : ℕ} (S : ReconstructionState n b), RationalReconstruction.IsEeaTable S →
    ∀ {r s t rStar tStar : ℤ} {j : ℕ},
    0 < tStar → RationalReconstruction.IsEeaThreshold S rStar j →
      r = (n : ℤ) * s + (b : ℤ) * t → r.natAbs ≤ rStar → 0 < t.natAbs →
        t.natAbs ≤ tStar → 0 < (S.t j).natAbs)

#check (RationalReconstruction.tDenomBound_le :
  ∀ {n b : ℕ} (S : ReconstructionState n b), RationalReconstruction.IsEeaTable S →
    ∀ {r s t rStar tStar : ℤ} {j : ℕ},
    0 < tStar → RationalReconstruction.IsEeaThreshold S rStar j →
      r = (n : ℤ) * s + (b : ℤ) * t → r.natAbs ≤ rStar → 0 < t.natAbs →
        t.natAbs ≤ tStar → (S.t j).natAbs ≤ tStar)

#check (RationalReconstruction.reconstruction :
  ∀ {n b : ℕ} (S : ReconstructionState n b), RationalReconstruction.IsEeaTable S →
    ∀ {r s t rStar tStar : ℤ} {j : ℕ},
    0 < tStar → RationalReconstruction.IsEeaThreshold S rStar j →
      r = (n : ℤ) * s + (b : ℤ) * t → r.natAbs ≤ rStar → 0 < t.natAbs →
        t.natAbs ≤ tStar → 2 * rStar * tStar < (n : ℤ) →
          ∃ q : ℤ, q ≠ 0 ∧ r = S.r j * q ∧ s = S.s j * q ∧ t = S.t j * q)
