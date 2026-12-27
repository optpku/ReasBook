/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Lemma_11_41_PrincipalUnits
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Order.Monotone.Defs
public import Mathlib.RingTheory.Norm.Defs

@[expose] public section

noncomputable section

universe u v

namespace NumberField

namespace Ramification

variable {K : Type u} [Field K]

def unitFiltration (A : ValuationSubring K) (i : ℤ) : Subgroup Kˣ :=
  if i ≤ -1 then ⊤ else A.higherPrincipalUnitGroup i.toNat

theorem unitFiltration_neg_one (A : ValuationSubring K) : unitFiltration A (-1) = ⊤ := by
  rfl

/-- The defining values of the filtration at the nonnegative levels: for `i ≥ 0` the group
`U_K ^ (i)` is the higher principal unit group `1 + 𝔪_A ^ i = A.higherPrincipalUnitGroup i`. -/
theorem unitFiltration_of_nonneg (A : ValuationSubring K) {i : ℤ} (hi : 0 ≤ i) :
    unitFiltration A i = A.higherPrincipalUnitGroup i.toNat := by
  unfold unitFiltration
  split <;> first | rfl | (exfalso; omega)

theorem unitFiltration_zero (A : ValuationSubring K) : unitFiltration A 0 = A.unitGroup := by
  rw [unitFiltration_of_nonneg _ (le_refl _)]
  exact A.higherPrincipalUnitGroup_zero

theorem unitFiltration_one (A : ValuationSubring K) :
    unitFiltration A 1 = A.principalUnitGroup := by
  rw [unitFiltration_of_nonneg _ (by decide : (0:ℤ) ≤ 1)]
  exact A.higherPrincipalUnitGroup_one

theorem unitFiltration_antitone (A : ValuationSubring K) : Antitone (unitFiltration A) := by
  intro i j hij
  by_cases hi : i ≤ -1
  · have ht : unitFiltration A i = ⊤ := by simp [unitFiltration, hi]
    rw [ht]
    exact le_top
  · have hj : ¬ j ≤ -1 := fun h => hi (hij.trans h)
    simp only [unitFiltration, if_neg hi, if_neg hj]
    intro x hx
    change x ∈ A.unitGroup ∧ ∃ a ∈ IsLocalRing.maximalIdeal A ^ j.toNat, (x : K) = 1 + (a : K) at hx
    change x ∈ A.unitGroup ∧ ∃ a ∈ IsLocalRing.maximalIdeal A ^ i.toNat, (x : K) = 1 + (a : K)
    rcases hx with ⟨hu, a, ha, he⟩
    have hpow : IsLocalRing.maximalIdeal A ^ j.toNat ≤ IsLocalRing.maximalIdeal A ^ i.toNat :=
      Ideal.pow_le_pow_right (Int.toNat_le_toNat hij)
    exact ⟨hu, a, hpow ha, he⟩

/-- Membership in the filtration: a unit `x` of `K` lies in `U_K ^ (i)` if and only if `i ≤ -1`
(where the group is all of `K^*`) or `x ∈ 1 + 𝔪_A ^ i`. This exposes the definition through
`ValuationSubring.mem_higherPrincipalUnitGroup_iff` for the levels `i ≥ 0`. -/
theorem mem_unitFiltration_iff (A : ValuationSubring K) (i : ℤ) (x : Kˣ) :
    x ∈ unitFiltration A i ↔ i ≤ -1 ∨ x ∈ A.higherPrincipalUnitGroup i.toNat := by
  unfold unitFiltration
  split <;> first
  | have h : i ≤ -1 := by omega
    simp [h]
  | have h : ¬ i ≤ -1 := by omega
    simp [h]

noncomputable def normUnitFiltration (F : Type u) [Field F] (E : Type v) [Field E]
    [Algebra F E] (B : ValuationSubring E) (i : ℤ) : Subgroup Fˣ :=
  (unitFiltration B i).map (Units.map (Algebra.norm F : E →* F))

/-- Membership in the norm image: a unit `x` of `F` lies in `N_F ^ E(U_E ^ (i))` if and only if
it is the norm of a unit `y ∈ U_E ^ (i)`, i.e. `x = N_F ^ E(y)`. -/
theorem mem_normUnitFiltration_iff {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
    {B : ValuationSubring E} {i : ℤ} {x : Fˣ} :
    x ∈ normUnitFiltration F E B i ↔
      ∃ y ∈ unitFiltration B i, Algebra.norm F (y : E) = (x : F) := by
  unfold normUnitFiltration
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨y, hy, ?_⟩
    simpa using congrArg (fun u : Fˣ => (u : F)) he
  · rintro ⟨y, hy, he⟩
    refine ⟨y, hy, ?_⟩
    apply Units.ext
    simpa using he

end Ramification

end NumberField
