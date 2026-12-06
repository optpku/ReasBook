/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Thue

/-!
# Theorem 2.10.3: Thue's lemma

The reusable statement of Thue's lemma is `ReasLib.thue_lemma`.
-/

/-
Theorem 2.10.3 (Thue's lemma): for integers `n, b, r*, t*` with `0 < r* ≤ n < r* · t*`, there
exist integers `r, t` with `r ≡ b · t (mod n)`, `|r| < r*`, and `0 < |t| < t*`.
-/
#check (ReasLib.thue_lemma :
  ∀ (n b rStar tStar : ℤ), 0 < rStar → rStar ≤ n → n < rStar * tStar →
    ∃ r t : ℤ, Int.ModEq n r (b * t) ∧ r.natAbs < rStar.natAbs ∧ 0 < t.natAbs ∧
      t.natAbs < tStar.natAbs)
