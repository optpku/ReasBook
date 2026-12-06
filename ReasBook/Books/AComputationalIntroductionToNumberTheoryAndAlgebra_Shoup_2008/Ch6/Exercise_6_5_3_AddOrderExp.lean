/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Exercise 6.5.3: annihilator exponents and the additive order of a group element

Reusable foundation for Shoup, Exercise 6.40 (carried under this item's label `Exercise 6.5.3`,
§6.5 Cyclic groups).

The source fixes an abelian group `G`, an element `a`, and a positive integer `m` with `m • a = 0`,
and for each prime `pᵢ` in the factorization `m = p₁^{e₁}···pᵣ^{eᵣ}` defines `fᵢ` to be the largest
non-negative integer with `fᵢ ≤ eᵢ` and `(m / pᵢ^{fᵢ}) • a = 0`. That datum, the source's `fᵢ`, is
the ℕ-valued function `addNsmulOrderExp m a p` defined here as the supremum of all admissible
exponents `f ≤ m.factorization p` with `(m / p ^ f) • a = 0`. Because `m • a = 0` always makes
`f = 0` admissible, this set is non-empty, and its supremum is the source's `fᵢ`; the admissible
set is closed under `min` and `max`, so the supremum is itself an admissible value (recorded by
`addNsmulOrderExp_le` and `addNsmulOrderExp_pow_smul_eq_zero`).

Also recorded here is the canonical p-adic factorization of the additive order itself,
`addOrderOf_eq_prod_primeFactors_pow_factorization`, the `fᵢ = 0` case of the main formula.
-/

public section

universe u

namespace Ch6

/-- The source's exponent `fᵢ` (Exercise 6.5.3): for a positive integer `m` annihilating `a` and a
prime `pᵢ` of `m`, `addNsmulOrderExp m a p` is the largest non-negative integer `f` with
`f ≤ m.factorization p` and `(m / p ^ f) • a = 0`, i.e. the supremum of the admissible exponents.

This is a concrete ℕ-valued datum, not a proof obligation; the defining properties are exposed by
`addNsmulOrderExp_le` and `addNsmulOrderExp_pow_smul_eq_zero`. It is defined for every `p`, and for
`p ∈ m.primeFactors` it is the source's `fᵢ` with `eᵢ = m.factorization p`. -/
noncomputable def addNsmulOrderExp {G : Type u} [AddMonoid G] (m : ℕ) (a : G) (p : ℕ) : ℕ :=
  sSup {f : ℕ | f ≤ m.factorization p ∧ (m / p ^ f) • a = 0}

/-- The source constraint `fᵢ ≤ eᵢ`: the exponent `addNsmulOrderExp m a p` never exceeds the
`p`-adic exponent `m.factorization p` of `m`. -/
theorem addNsmulOrderExp_le {G : Type u} [AddMonoid G] (m : ℕ) (a : G) (p : ℕ) :
    addNsmulOrderExp m a p ≤ m.factorization p :=
  sorry

/-- The annihilating condition on `fᵢ`: whenever `0 < m` and `m • a = 0`, the exponent
`f = addNsmulOrderExp m a p` satisfies `(m / p ^ f) • a = 0`. Equivalently `p ^ f` is the largest
`p`-power whose removal from `m` still annihilates `a`. -/
theorem addNsmulOrderExp_pow_smul_eq_zero {G : Type u} [AddMonoid G] (m : ℕ) (a : G) (p : ℕ)
    (hm : 0 < m) (ha : m • a = 0) :
    (m / p ^ addNsmulOrderExp m a p) • a = 0 :=
  sorry

/-- Source-semantic companion bundle for the datum `addNsmulOrderExp`: the source's two defining
conditions `fᵢ ≤ eᵢ` and `(m / pᵢ^{fᵢ}) • a = 0` hold together for `fᵢ = addNsmulOrderExp m a p`. -/
theorem addNsmulOrderExp_spec {G : Type u} [AddMonoid G] (m : ℕ) (a : G) (p : ℕ)
    (hm : 0 < m) (ha : m • a = 0) :
    addNsmulOrderExp m a p ≤ m.factorization p ∧ (m / p ^ addNsmulOrderExp m a p) • a = 0 :=
  sorry

/-- Every admissible removal exponent lies at or below the largest one. -/
theorem addNsmulOrderExp_maximal {G : Type u} [AddMonoid G] (m : ℕ) (a : G)
    (p f : ℕ) (hf : f ≤ m.factorization p) (h : (m / p ^ f) • a = 0) :
    f ≤ addNsmulOrderExp m a p :=
  sorry

/-- Removing a larger admissible power cannot still annihilate the element. -/
theorem addNsmulOrderExp_lt_of_not_pow_smul_eq_zero {G : Type u} [AddMonoid G] (m : ℕ) (a : G)
    (p f : ℕ) (hp : p.Prime) (hm : 0 < m) (ha : m • a = 0)
    (hf : f ≤ m.factorization p) (h : (m / p ^ f) • a ≠ 0) :
    addNsmulOrderExp m a p < f :=
  sorry

/-- Canonical p-adic factorization of the additive order of a finite-order element: for
`a` of finite additive order, `addOrderOf a = ∏ p ∈ (addOrderOf a).primeFactors, p ^
(addOrderOf a).factorization p`. This is the `fᵢ = 0` case of the source formula, written with the
mathlib `Nat.factorization` / `Nat.primeFactors` owner. -/
theorem addOrderOf_eq_prod_primeFactors_pow_factorization {G : Type u} [AddMonoid G] (a : G)
    (ha : IsOfFinAddOrder a) :
    addOrderOf a = ∏ p ∈ (addOrderOf a).primeFactors, p ^ (addOrderOf a).factorization p :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by the `addNsmulOrderExp` foundation: the additive order of an
-- element, its divisibility/annihilator API, and the `Nat` prime-factorization owners.
#check @addOrderOf
#check @addOrderOf_eq_iff
#check @addOrderOf_dvd_iff_nsmul_eq_zero
#check @IsOfFinAddOrder
#check @Nat.factorization
#check @Nat.Prime.pow_dvd_iff_le_factorization
#check @Nat.prod_primeFactors_pow_factorization
#check Ch6.addNsmulOrderExp
