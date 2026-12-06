/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Totient
public import Mathlib.Data.Nat.Totient

/-!
# Theorem 2.6.1: multiplicativity of Euler's `φ` over a pairwise coprime family

If `{nᵢ}ᵢ₌₁ᵏ` is a pairwise relatively prime family of positive integers and
`n := ∏ᵢ nᵢ`, then `φ(n) = ∏ᵢ φ(nᵢ)`.
-/

/- Theorem 2.6.1: for a pairwise coprime finite family of positive integers, the totient of the
product is the product of the totients. -/
#check (Nat.totient_prod_of_pairwise_coprime :
  {ι : Type} → {s : ι → ℕ} → {t : Finset ι} →
    (∀ i ∈ t, s i ≠ 0) → Set.Pairwise t (Function.onFun Nat.Coprime s) →
      (∏ i ∈ t, s i).totient = ∏ i ∈ t, (s i).totient)

/- Two-factor owner: multiplicativity of the totient for coprime natural numbers. -/
#check (Nat.totient_mul : ∀ {m n : ℕ}, m.Coprime n → (m * n).totient = m.totient * n.totient)
