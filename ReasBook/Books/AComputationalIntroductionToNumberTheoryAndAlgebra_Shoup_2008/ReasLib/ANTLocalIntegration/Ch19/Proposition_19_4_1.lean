/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_2_Conjugates
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_4
public import Mathlib.Data.Int.ModEq
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Proposition 19.4.1: the Frobenius conjugates of an element

In the standing setup of §19.4 (`Remark 19.4.1`), let `F` be a finite field, let `E/F` be a
finite extension of degree `ℓ = [E : F]`, and let `σ` be the `q`-power Frobenius automorphism
of `E` over `F`, with `q = #F`. For `α : E`, let `k = Function.minimalPeriod ⇑σ α` be the least
positive exponent with `σ^k α = α`.

This file states Proposition 19.4.1 as atomic labeled entries: (1) the iterates
`α, σ α, …, σ^(k-1) α` are all distinct; (2) `σ^k α = α`; (3) for every integer `i`, the iterate
`σ^i α` only depends on `i` modulo `k`, and the conjugates of `α` are exactly these `k`
iterates; (4) `σ^n α = α` if and only if `k ∣ n`, hence `k ∣ ℓ`; (5) for nonzero `α`, the
conjugates are powers of `α`, and all conjugates lie in `F⟮α⟯`.
-/

public section

universe u v

open Ch19.Remark_19_4_2

namespace Ch19.Proposition_19_4_1

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]
  [Algebra.IsAlgebraic F E] [Finite E]

/-- The ambient field degree is a period of every element. -/
private theorem finrank_is_frobenius_period (α : E) :
    Function.IsPeriodicPt (FiniteField.frobeniusAlgEquivOfAlgebraic F E)
      (Module.finrank F E) α := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  change (σ : E → E)^[Module.finrank F E] α = α
  rw [← congrFun (AlgEquiv.coe_pow σ (Module.finrank F E)),
    ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, pow_orderOf_eq_one]
  rfl

/-- Proposition 19.4.1 (1). The iterates `α, σ α, …, σ^(k-1) α` of `α` under the `q`-power
Frobenius `σ` are pairwise distinct, where `k = Function.minimalPeriod ⇑σ α`: the iterate map
`n ↦ σ^n α` is injective on the indices `n < k`. This is the Frobenius form of
`Function.iterate_injOn_Iio_minimalPeriod`, specialized to the Frobenius automorphism. -/
theorem frobenius_iterate_injOn_Iio_minimalPeriod (α : E) :
    Set.InjOn (fun n : ℕ ↦ (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[n] α)
      (Set.Iio (Function.minimalPeriod ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α)) :=
  by
  exact Function.iterate_injOn_Iio_minimalPeriod

/-- Proposition 19.4.1 (2). `σ^k α = α`, where `σ` is the `q`-power Frobenius and
`k = Function.minimalPeriod ⇑σ α`. -/
theorem frobenius_iterate_eq_self (α : E) :
    (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[
        Function.minimalPeriod ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α] α = α :=
  by
  exact Function.iterate_minimalPeriod

/-- Proposition 19.4.1 (3). For every integer `i`, `σ^i α = σ^j α` where
`j = i mod k` and `k = Function.minimalPeriod ⇑σ α`; the integer iterates are the `zpow`
powers of the Frobenius automorphism. -/
theorem frobenius_iterate_eq_mod (α : E) (i : ℤ) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F E) ^ (i % ((Function.minimalPeriod
        ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α : ℤ)))) α =
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F E) ^ i) α :=
  by
  exact MulAction.zpow_smul_mod_minimalPeriod
    (FiniteField.frobeniusAlgEquivOfAlgebraic F E) α i

/-- Proposition 19.4.1 (3), companion. The `k = Function.minimalPeriod ⇑σ α` iterates
`σ^j α` with `j < k` are exactly the conjugates of `α`, i.e. exactly the elements that are
`σ`-iterates of `α`. -/
theorem mem_conjugacyClass_iff_exists_lt (α β : E) :
    β ∈ conjugacyClass ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α ↔
      ∃ j : ℕ, j < Function.minimalPeriod ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α ∧
        (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[j] α = β :=
  by
  rw [mem_conjugacyClass_iff, isConjugate_iff_exists_iterate]
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  have hpos : 0 < Function.minimalPeriod (σ : E → E) α :=
    Nat.pos_of_dvd_of_pos (finrank_is_frobenius_period α).minimalPeriod_dvd Module.finrank_pos
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n % Function.minimalPeriod (σ : E → E) α, Nat.mod_lt _ hpos,
      Function.iterate_mod_minimalPeriod_eq⟩
  · rintro ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩

/-- Proposition 19.4.1 (3), companion (set form). The conjugates of `α` under the `q`-power
Frobenius `σ` are exactly the `k = Function.minimalPeriod ⇑σ α` distinct iterates
`α, σ α, …, σ^(k-1) α`. Decidable equality of `E` is only needed to form the finite orbit as a
`Finset`. -/
theorem conjugacyClass_eq_range [DecidableEq E] (α : E) :
    conjugacyClass ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α =
      ((Finset.range
          (Function.minimalPeriod ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α)).image
        fun j : ℕ ↦ (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[j] α : Finset E) :=
  by
  ext β
  rw [mem_conjugacyClass_iff_exists_lt]
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]

/-- Proposition 19.4.1 (4). `σ^n α = α` if and only if `k = Function.minimalPeriod ⇑σ α`
divides `n`. -/
theorem frobenius_iterate_eq_self_iff_dvd (α : E) (n : ℕ) :
    (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[n] α = α ↔
      Function.minimalPeriod ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α ∣ n :=
  by
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- Proposition 19.4.1 (4), companion. Since `σ^ℓ α = α` for the degree `ℓ = [E : F]`
(`Ch19.Remark_19_4_4.frobenius_iterate_finrank_eq_id`), the period
`k = Function.minimalPeriod ⇑σ α` divides `ℓ` by `frobenius_iterate_eq_self_iff_dvd`. The
uniform conclusion `k ∣ ℓ` is stated without a nonzero restriction on `α`. -/
theorem frobeniusPeriod_dvd_finrank (α : E) :
    Function.minimalPeriod ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α ∣
      Module.finrank F E :=
  by
  exact (finrank_is_frobenius_period α).minimalPeriod_dvd

/-- Proposition 19.4.1 (5). Every conjugate of a nonzero `α : E` under the `q`-power Frobenius
is a natural-number power of `α`. -/
theorem conjugates_mem_powers (α : E) (hα : α ≠ 0) (β : E) :
    β ∈ conjugacyClass ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α →
      β ∈ Submonoid.powers α :=
  by
  intro h
  rw [mem_conjugacyClass_iff, isConjugate_iff_exists_iterate] at h
  obtain ⟨n, rfl⟩ := h
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  exact ⟨_, rfl⟩

/-- Proposition 19.4.1 (5), companion. Every conjugate of `α` under the `q`-power Frobenius
belongs to the subfield `F⟮α⟯` generated by `α` over `F`. -/
theorem conjugates_mem_adjoin (α : E) (β : E) :
    β ∈ conjugacyClass ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α →
      β ∈ IntermediateField.adjoin F {α} :=
  by
  intro h
  rw [mem_conjugacyClass_iff, isConjugate_iff_exists_iterate] at h
  obtain ⟨n, rfl⟩ := h
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self F α) _


/-- The source's divisibility condition uses arbitrary integer powers. -/
theorem frobenius_zpow_apply_eq_self_iff_dvd (a : E) (i : ℤ) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F E) ^ i) a = a ↔
      (Function.minimalPeriod (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E)) a : ℤ) ∣ i := by
  exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd
    (a := FiniteField.frobeniusAlgEquivOfAlgebraic F E) (b := a)

theorem conjugates_mem_algebraAdjoin (a b : E)
    (h : b ∈ conjugacyClass ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) a) :
    b ∈ Algebra.adjoin F ({a} : Set E) := by
  rw [mem_conjugacyClass_iff, isConjugate_iff_exists_iterate] at h
  obtain ⟨n, rfl⟩ := h
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton a)) _

end Ch19.Proposition_19_4_1

end
