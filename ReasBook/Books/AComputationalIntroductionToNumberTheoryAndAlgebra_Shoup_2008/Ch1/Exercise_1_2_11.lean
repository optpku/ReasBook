/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.Divisors

/-!
# Exercise 1.2.11

For a positive integer `n`, write `D_n` for the set of positive divisors of `n`, i.e.
`D_n = n.divisors`. For coprime positive integers `n₁, n₂`, the map `(d₁, d₂) ↦ d₁ * d₂` is a
bijection `D_{n₁} × D_{n₂} ≃ D_{n₁ * n₂}`, so the two sets are in one-to-one correspondence.

The bundled bijection is `Nat.Coprime.divisorsMulEquiv`.
-/

open Nat Finset
open scoped Pointwise

/-
Exercise 1.2.11

For each positive integer `n` let `D_n` be the set of positive divisors of `n`. For relatively
prime positive integers `n₁`, `n₂`, the map sending `(d₁, d₂) ∈ D_{n₁} × D_{n₂}` to `d₁ * d₂` is a
one-to-one correspondence between `D_{n₁} × D_{n₂}` and `D_{n₁ * n₂}`.
-/
#check (Nat.Coprime.divisorsMulEquiv :
  ∀ {m n : ℕ}, m.Coprime n → ↥(m.divisors ×ˢ n.divisors) ≃ (m * n).divisors)
#check (Nat.Coprime.divisorsMulEquiv_apply :
  ∀ {m n : ℕ} (hmn : m.Coprime n) (p : ↥(m.divisors ×ˢ n.divisors)),
    (Nat.Coprime.divisorsMulEquiv hmn p : ℕ) = (p.val.1 : ℕ) * (p.val.2 : ℕ))
#check (Nat.Coprime.divisorsMulEquiv_symm_apply_prod :
  ∀ {m n : ℕ} (hmn : m.Coprime n) (d : (m * n).divisors),
    ((Nat.Coprime.divisorsMulEquiv hmn).symm d).val.1
      * ((Nat.Coprime.divisorsMulEquiv hmn).symm d).val.2 = (d : ℕ))
#check (Nat.Coprime.mem_divisorsMulEquiv_iff :
  ∀ {m n : ℕ} (hmn : m.Coprime n) {k : ℕ},
    (k ∈ (m * n).divisors ↔
      ∃! p : ↥(m.divisors ×ˢ n.divisors), (Nat.Coprime.divisorsMulEquiv hmn p : ℕ) = k))
#check (Nat.Coprime.divisorsMulMap_bijective :
  ∀ {m n : ℕ}, m.Coprime n → Function.Bijective (Nat.Coprime.divisorsMulMap m n))

-- Canonical mathlib facts underlying the correspondence: unconditional multiplicativity of
-- `Nat.divisors`, the coprime injectivity of the coordination map, and the cardinality consequence.
#check Nat.divisors_mul
#check Nat.Coprime.divisors_mul
#check Nat.Coprime.mul_injOn_divisors
#check Nat.Coprime.card_divisors_mul
