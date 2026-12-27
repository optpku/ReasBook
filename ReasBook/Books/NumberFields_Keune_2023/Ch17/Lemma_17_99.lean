/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import NumberFields_Keune_2023.Ch17.Lemma_17_98
public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Positive
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Lemma 17.43 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch17

universe u

open NumberField.Ramification

/-- Restrict the inverse Herbrand function to integer levels by taking its integer part.
For the cyclic prime-degree extensions below it already takes integer values at levels `i ≥ -1`. -/
noncomputable def inverseHerbrandInt (F E : Type u) [Field F] [Field E] [ValuativeRel E]
    [Algebra F E] [FiniteDimensional F E] (i : ℤ) : ℤ :=
  Int.floor (psi (herbrandPhiHomeomorph F E) (i : ℝ))

theorem inverseHerbrandInt_cast_of_cyclic_prime
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hdegree : Module.finrank F E = ℓ) [IsCyclic Gal(E/F)]
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)
    (i : ℤ) (hi : -1 ≤ i) :
    (inverseHerbrandInt F E i : ℝ) = psi (herbrandPhiHomeomorph F E) (i : ℝ) := by
  have h := inverse_herbrand_cyclic_prime F E ℓ hℓ hdegree t ht
  unfold inverseHerbrandInt
  by_cases ht_unramified : t = -1
  · rw [(h.2.1 ht_unramified).2 (i : ℝ) (by exact_mod_cast hi)]
    simp
  have ht_nonneg : 0 ≤ t := by
    have := ht.1
    omega
  by_cases hit : i ≤ t
  · rw [(h.2.2 ht_nonneg).1 (i : ℝ) (by exact_mod_cast hit)]
    simp
  · have hti : t ≤ i := le_of_not_ge hit
    rw [(h.2.2 ht_nonneg).2 (i : ℝ) (by exact_mod_cast hti)]
    have hcast : (ℓ : ℝ) * ((i : ℝ) - (t : ℝ)) + (t : ℝ) =
        ((((ℓ : ℤ) * (i - t) + t) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, Int.floor_intCast]

/-- Exact integer levels, including the exceptional unramified branch. -/
theorem inverseHerbrandInt_levels
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hdegree : Module.finrank F E = ℓ) [IsCyclic Gal(E/F)]
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)
    (i : ℤ) (hi : -1 ≤ i) :
    inverseHerbrandInt F E i = if t = -1 ∨ i ≤ t then i else (ℓ:ℤ) * (i-t) + t := by
  have h := inverse_herbrand_cyclic_prime F E ℓ hℓ hdegree t ht
  apply (Int.cast_injective (α:=ℝ))
  rw [inverseHerbrandInt_cast_of_cyclic_prime F E ℓ hℓ hdegree t ht i hi]
  by_cases hn : t = -1
  · rw [if_pos (Or.inl hn), (h.2.1 hn).2 _ (by exact_mod_cast hi)]
  have ht0 : 0 ≤ t := by have := ht.1;omega
  by_cases hl : i ≤ t
  · rw [if_pos (Or.inr hl), (h.2.2 ht0).1 _ (by exact_mod_cast hl)]
  · rw [if_neg (not_or.mpr ⟨hn,hl⟩), (h.2.2 ht0).2 _ (by exact_mod_cast (le_of_not_ge hl))]
    push_cast
    rfl

/-- The quotient of the actual right and left derivatives of the inverse Herbrand function. -/
noncomputable def inverseHerbrandDerivativeRatio (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin ψ (Set.Ici x) x / derivWithin ψ (Set.Iic x) x

theorem inverseHerbrandDerivativeRatio_eq_psiRatio
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hdegree : Module.finrank F E = ℓ) [IsCyclic Gal(E/F)]
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)
    (i : ℤ) (hi : -1 ≤ i) :
    inverseHerbrandDerivativeRatio (psi (herbrandPhiHomeomorph F E)) (i : ℝ) =
      psiRatio (ramificationFiltration F E) (inverseHerbrandInt F E) i := by
  rw [inverseHerbrandDerivativeRatio, NormSteps.derivative F E ℓ hℓ hdegree t ht i]
  have hmin := ht.1
  have he := inverseHerbrandInt_levels F E ℓ hℓ hdegree t ht i hi
  by_cases h : i = t
  · rw [if_pos h,psiRatio,he,if_pos (Or.inr h.le),h,ht.2.1 t hmin le_rfl,
      ht.2.2 (t+1) le_rfl,Subgroup.card_top,Subgroup.card_bot,IsGalois.card_aut_eq_finrank,
      hdegree,Nat.cast_one,div_one]
  rw [if_neg h]
  symm
  apply psiRatio_eq_one_of_eq
  rw [he]
  by_cases hlt : i < t
  · rw [if_pos (Or.inr hlt.le),ht.2.1 i hi hlt.le,ht.2.1 (i+1) (by omega) (by omega)]
  have hh : t+1 ≤ if t = -1 ∨ i ≤ t then i else (ℓ:ℤ)*(i-t)+t := by
    split
    · omega
    have hp := mul_pos (show (0:ℤ) < ℓ by exact_mod_cast hℓ.pos) (show 0 < i-t by omega)
    omega
  exact (ht.2.2 _ hh).trans (ht.2.2 _ (by omega)).symm

theorem unit_norm_indices_cyclic_prime
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    (ℓ : ℕ) (hℓ : ℓ.Prime) (hdegree : Module.finrank F E = ℓ) [IsCyclic Gal(E/F)]
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)

    (i : ℤ) (hi : -1 ≤ i) :
    let ψ := inverseHerbrandInt F E
    let U := unitFiltration (ValuativeRel.valuation F).valuationSubring
    let N := normUnitFiltration F E (ValuativeRel.valuation E).valuationSubring
    let ratio := inverseHerbrandDerivativeRatio (psi (herbrandPhiHomeomorph F E)) (i : ℝ)
    N (ψ i) ≤ U i ∧ N (ψ i + 1) ≤ U (i + 1) ∧
      (((U (i + 1) ⊔ N (ψ i)).relIndex (U i) : ℝ) ≤ ratio) ∧
      ratio = (if i = t then (ℓ : ℝ) else 1) := by
  have he := inverseHerbrandInt_levels F E ℓ hℓ hdegree t ht i hi
  have hb : NormSteps.Layer F E i (inverseHerbrandInt F E i) (if i = t then ℓ else 1) := by
    rw [he]
    have hmin := ht.1
    by_cases h : i ≤ 0
    · rw [if_pos (by omega : t = -1 ∨ i ≤ t)]
      exact NormSteps.boundary F E ℓ hℓ hdegree t ht i hi h
    lift i to ℕ using (show 0 ≤ i by omega)
    by_cases ht' : t = -1
    · rw [if_pos (Or.inl ht'),if_neg (show (i:ℤ) ≠ t by omega)]
      exact NormSteps.positive_unramified F E ℓ hℓ hdegree t ht ht' i (by omega)
    · simp only [ht',false_or]
      exact NormSteps.ramified F E ℓ hℓ hdegree t ht (by omega) i (by omega)
  refine ⟨hb.1,hb.2.1,?_,NormSteps.derivative F E ℓ hℓ hdegree t ht i⟩
  rw [inverseHerbrandDerivativeRatio,NormSteps.derivative F E ℓ hℓ hdegree t ht i]
  simpa only [Nat.cast_ite,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr hb.2.2

end NumberFieldText.Ch17
