/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.CoprimeProd
public import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Exercise 1.2.6

Let `a, b₁, …, b_k` be integers. Then `gcd(a, b₁ ⋯ b_k) = 1` exactly when `gcd(a, bᵢ) = 1`
for every `i = 1, …, k`.

The finite family `b₁, …, b_k` is rendered as `s : ι → ℤ` indexed by `i ∈ t` for a
`Finset t`, so the product is `∏ i ∈ t, s i`. The statement is the shared owner
`Int.gcd_prod_eq_one_iff`, whose proof reduces to the canonical mathlib facts
`IsCoprime.prod_right_iff` (general commutative semiring form) and
`Int.isCoprime_iff_gcd_eq_one` (the `ℤ` coprime/gcd bridge).
-/

public section

universe u

/- Exercise 1.2.6: for integers `a` and `b₁, …, b_k`, `gcd(a, b₁ ⋯ b_k) = 1` if and only if
`gcd(a, bᵢ) = 1` for all `i`. -/
#check (Int.gcd_prod_eq_one_iff :
  ∀ {ι : Type u} {a : ℤ} {t : Finset ι} {s : ι → ℤ},
    Int.gcd a (∏ i ∈ t, s i) = 1 ↔ ∀ i ∈ t, Int.gcd a (s i) = 1)

-- Canonical mathlib API underlying the exercise:
#check (IsCoprime.prod_right_iff :
  ∀ {R : Type} [CommSemiring R] {ι : Type} {x : R} {t : Finset ι} {s : ι → R},
    IsCoprime x (∏ i ∈ t, s i) ↔ ∀ i ∈ t, IsCoprime x (s i))
#check (Int.isCoprime_iff_gcd_eq_one : ∀ {m n : ℤ}, IsCoprime m n ↔ Int.gcd m n = 1)
#check (Nat.coprime_prod_right_iff :
  ∀ {ι : Type} {a : ℕ} {t : Finset ι} {s : ι → ℕ},
    Nat.Coprime a (∏ i ∈ t, s i) ↔ ∀ i ∈ t, Nat.Coprime a (s i))

end
