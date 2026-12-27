/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Index
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Finiteness
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Successor

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormTower
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]
open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]
open NormSteps
local notation "V[" A "," B "]" => ramificationFiltration A B
local notation "φ[" A "," B "]" => herbrandPhi A B
local notation "𝓝[" A "," B "]" => Units.map (Algebra.norm A : B →* A)

/-- The assertion at a single level, recording the inverse relation as well.
Keeping it existential will construct the integer inverse levels by induction. -/
def Estimate (i s : ℤ) : Prop :=
  -1 ≤ s ∧ φ[F,E] (s:ℝ) = (i:ℝ) ∧
  N[F,E] s ≤ U[F] i ∧ N[F,E] (s+1) ≤ U[F] (i+1) ∧
    (((U[F] (i+1) ⊔ N[F,E] s).relIndex (U[F] i) : ℕ) : ℝ) ≤
      (Nat.card (V[F,E] s) : ℝ) / Nat.card (V[F,E] (s+1))

lemma finite_norm_index (i s : ℤ) (hi : -1 ≤ i) (h : Estimate F E i s) :
    (U[F] (i+1) ⊔ N[F,E] s).relIndex (U[F] i) ≠ 0 := by
  by_cases he : i = -1
  · subst i
    have hs : s = -1 := by
      apply (Int.cast_injective (α:=ℝ))
      apply (herbrandPhi_strictMono F E).injective
      rw [h.2.1,Int.cast_neg,Int.cast_one,herbrandPhi_neg_one]
    rw [hs,neg_add_cancel,unitFiltration_neg_one,Subgroup.relIndex_top_right]
    exact finite_bottom F E
  exact finite_level F i (by omega) _ le_sup_left

lemma map_norm (K : Type u) [Field K] [Algebra F K] [Algebra K E]
    [IsScalarTower F K E] [FiniteDimensional F K] [FiniteDimensional K E] (s : ℤ) :
    N[F,E] s = (N[K,E] s).map 𝓝[F,K] := by
  have h : 𝓝[F,E] = 𝓝[F,K].comp 𝓝[K,E] :=
    MonoidHom.ext fun y => Units.ext (Algebra.norm_norm (R:=F) (S:=K) (a:=(y:E))).symm
  rw [normUnitFiltration,normUnitFiltration,Subgroup.map_map,h]

end NumberField.Ramification.NormTower
