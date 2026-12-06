/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Units

/-!
# Assumption 19.4.1: conjugates and the degree as the order of `q` modulo `r`

Let `E/F` be a finite extension of finite fields, put `q = #F`, and let `α : E` be
nonzero with multiplicative order `r = orderOf (Units.mk0 α hα)`. The source records
that every Frobenius conjugate `σ^[i] α` has the same multiplicative order `r`; that
`r ∣ q ^ ℓ - 1` and equivalently `q ^ ℓ ≡ 1 [MOD r]`, where `ℓ = [E : F]`; and that the
degree `k = (minpoly F α).natDegree` of `α` is the smallest positive integer with
`q ^ k ≡ 1 [MOD r]`, i.e. the multiplicative order of `q` modulo `r`. The degenerate case
`α = 0`, where the degree is `1`, is excluded after the source's preliminary remark.

The main conclusion is `Assumption 19.4.1 (5)`,
`(minpoly F α).natDegree = orderOf (ZMod.unitOfCoprime q hqr)`, with the coprimality
`hqr` derived from finiteness rather than assumed.
-/

open Polynomial

public section

universe u

namespace Ch19.Assumption_19_4_1

variable {F : Type u} {E : Type u} [Field F] [Fintype F] [Field E] [Finite E]
  [Algebra F E] [Algebra.IsAlgebraic F E]

/-- The `q`-power Frobenius automorphism `σ` of `E` over `F`, with `q = #F`. -/
noncomputable def frobenius (F : Type u) [Field F] [Fintype F] (E : Type u) [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] : E ≃ₐ[F] E :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F E

/-- The automorphism `frobenius F E` acts by the `q`-power map `x ↦ x ^ #F`. -/
theorem frobenius_apply (x : E) : frobenius F E x = x ^ Fintype.card F := sorry

/-- The `i`-th Frobenius conjugate `σ^[i] α` of `α`, for `σ = frobenius F E`. -/
noncomputable abbrev frobeniusPow (F : Type u) [Field F] [Fintype F] (E : Type u)
    [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (α : E) (i : ℕ) : E :=
  ((frobenius F E : (E ≃ₐ[F] E))^[i]) α

/-- A Frobenius conjugate `σ^[i] α` of a nonzero element is nonzero. -/
theorem frobeniusPow_ne_zero (α : E) (hα : α ≠ 0) (i : ℕ) : frobeniusPow F E α i ≠ 0 :=
  sorry

/-- The `i`-th Frobenius conjugate of `α` is the `#F ^ i`-power of `α`. -/
theorem frobeniusPow_eq_pow (α : E) (i : ℕ) :
    frobeniusPow F E α i = α ^ (Fintype.card F ^ i) :=
  sorry

/-- Assumption 19.4.1 (1): if `α ≠ 0` has multiplicative order `r`, then every conjugate
`σ^[i] α` also has multiplicative order `r`. -/
theorem orderOf_frobeniusPow (α : E) (hα : α ≠ 0) (i : ℕ) :
    orderOf (Units.mk0 (frobeniusPow F E α i) (frobeniusPow_ne_zero α hα i)) =
      orderOf (Units.mk0 α hα) :=
  sorry

/-- Assumption 19.4.1 (2): the multiplicative order `r` of a nonzero `α` divides
`q ^ ℓ - 1`, where `q = #F` and `ℓ = [E : F]`. -/
theorem orderOf_dvd_card_pow_finrank_sub_one (α : E) (hα : α ≠ 0) :
    orderOf (Units.mk0 α hα) ∣ Fintype.card F ^ Module.finrank F E - 1 :=
  sorry

/-- Assumption 19.4.1 (3): equivalently `q ^ ℓ ≡ 1 [MOD r]`, where `q = #F`,
`ℓ = [E : F]`, and `r` is the multiplicative order of a nonzero `α`. -/
theorem card_pow_finrank_modEq_one (α : E) (hα : α ≠ 0) :
    Fintype.card F ^ Module.finrank F E ≡ 1 [MOD orderOf (Units.mk0 α hα)] :=
  sorry

/-- Assumption 19.4.1 (4): the degree of a nonzero `α` over `F`,
`(minpoly F α).natDegree`, is a positive integer. -/
theorem natDegree_minpoly_pos_of_ne_zero (α : E) (hα : α ≠ 0) :
    0 < (minpoly F α).natDegree :=
  sorry

/-- Coprimality of `q = #F` with the multiplicative order `r` of a nonzero `α`, derived
from `r ∣ q ^ ℓ - 1`; it supplies the hypothesis of `ZMod.unitOfCoprime`. -/
theorem card_coprime_orderOf (α : E) (hα : α ≠ 0) :
    Nat.Coprime (Fintype.card F) (orderOf (Units.mk0 α hα)) :=
  sorry

/-- Assumption 19.4.1 (5): the degree of a nonzero `α` over `F` is the multiplicative
order of `q = #F` modulo `r = orderOf α`, i.e. the order of the unit
`ZMod.unitOfCoprime q hqr` in `(ZMod r)ˣ`. The coprimality `hqr = card_coprime_orderOf α hα`
is derived internally, not assumed. -/
theorem natDegree_minpoly_eq_orderOf_unitOfCoprime (α : E) (hα : α ≠ 0) :
    (minpoly F α).natDegree =
      orderOf (ZMod.unitOfCoprime (Fintype.card F) (card_coprime_orderOf α hα)) :=
  sorry

/-- Assumption 19.4.1 (6): for every positive `n`, `q ^ n ≡ 1 [MOD r]` holds if and only
if the degree `(minpoly F α).natDegree` of a nonzero `α` over `F` divides `n`. Hence the
degree is the smallest positive exponent with that congruence. -/
theorem modEq_one_iff_natDegree_dvd (α : E) (hα : α ≠ 0) {n : ℕ} (hn : 0 < n) :
    (Fintype.card F ^ n ≡ 1 [MOD orderOf (Units.mk0 α hα)] ↔
      (minpoly F α).natDegree ∣ n) :=
  sorry


/-- Assumption 19.4.1 (7): regarding `σ` as the `q`-power map, a Frobenius iterate of a
nonzero `α` satisfies `σ^[n] α = α` if and only if `q ^ n ≡ 1 [MOD r]`. -/
theorem frobeniusPow_eq_self_iff_modEq (α : E) (hα : α ≠ 0) (n : ℕ) :
    frobeniusPow F E α n = α ↔
      Fintype.card F ^ n ≡ 1 [MOD orderOf (Units.mk0 α hα)] :=
  sorry


/-- The zero case is separate from the multiplicative-order formula. -/
theorem natDegree_minpoly_zero : (minpoly F (0 : E)).natDegree = 1 := sorry

end Ch19.Assumption_19_4_1

end
