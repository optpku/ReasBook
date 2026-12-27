/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Estimate

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormTower
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]
open NormSteps
local notation "V[" A "," B "]" => ramificationFiltration A B
local notation "φ[" A "," B "]" => herbrandPhi A B
local notation "𝓝[" A "," B "]" => Units.map (Algebra.norm A : B →* A)

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

open IntermediateField
variable (H : Subgroup Gal(E/F)) [H.Normal]
variable [ValuativeRel (IntermediateField.fixedField H)] [TopologicalSpace (IntermediateField.fixedField H)] [IsNonarchimedeanLocalField (IntermediateField.fixedField H)]
   [(v₀ F).HasExtension (v₀ (IntermediateField.fixedField H))] [(v₀ (IntermediateField.fixedField H)).HasExtension (v₀ E)]
   [FiniteDimensional (IntermediateField.fixedField H) E]
local notation "res" => AlgEquiv.restrictNormalHom (IntermediateField.fixedField H)

set_option maxHeartbeats 1500000 in
lemma consecutive_orders (j s : ℤ) (hj : -1 ≤ j) (hs : -1 ≤ s)
    (h : φ[(IntermediateField.fixedField H),E] (s : ℝ) = (j : ℝ)) :
    (Nat.card (V[F,(IntermediateField.fixedField H)] j) : ℝ) / Nat.card (V[F,(IntermediateField.fixedField H)] (j+1)) *
      ((Nat.card (V[(IntermediateField.fixedField H),E] s) : ℝ) / Nat.card (V[(IntermediateField.fixedField H),E] (s+1))) =
        (Nat.card (V[F,E] s) : ℝ) / Nat.card (V[F,E] (s+1)) := by
  have h₀ := group_card F E H (s:ℝ)
  rw [h,at_integer F E s hs,at_integer (IntermediateField.fixedField H) E s hs,at_integer F (IntermediateField.fixedField H) j hj] at h₀
  have h₁ := group_card F E H ((s:ℝ)+1)
  have hlo : (j:ℝ) < φ[(IntermediateField.fixedField H),E] ((s:ℝ)+1) :=
    h ▸ herbrandPhi_strictMono (IntermediateField.fixedField H) E (lt_add_one (s:ℝ))
  have hhi : φ[(IntermediateField.fixedField H),E] ((s:ℝ)+1) ≤ (j:ℝ)+1 :=
    (phi_increment (IntermediateField.fixedField H) E s hs).trans_eq (congrArg (· + 1) h)
  rw [at_successor F (IntermediateField.fixedField H) _ j hj hlo hhi,at_successor F E _ s hs (lt_add_one _) le_rfl,
    at_successor (IntermediateField.fixedField H) E _ s hs (lt_add_one _) le_rfl] at h₁
  rw [h₀,h₁,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

set_option maxHeartbeats 1500000 in
lemma combine (i j s : ℤ) (h : Estimate F (IntermediateField.fixedField H) i j) (h' : Estimate (IntermediateField.fixedField H) E j s) :
    Estimate F E i s := by
  refine ⟨h'.1,?_,?_,?_,?_⟩
  · rw [composition F E H,h'.2.1,h.2.1]
  · rw [map_norm F E (IntermediateField.fixedField H)]
    exact (Subgroup.map_mono h'.2.2.1).trans h.2.2.1
  · rw [map_norm F E (IntermediateField.fixedField H)]
    exact (Subgroup.map_mono h'.2.2.2.1).trans h.2.2.2.1
  · rw [map_norm F E (IntermediateField.fixedField H),← consecutive_orders F E H j s h.1 h'.1 h'.2.1]
    have hidx := index_step 𝓝[F,(IntermediateField.fixedField H)] (U[F] i) (U[F] (i+1)) (U[(IntermediateField.fixedField H)] j) (U[(IntermediateField.fixedField H)] (j+1)) (N[(IntermediateField.fixedField H),E] s)
      (unitFiltration_antitone O[F] (by omega)) h'.2.2.1 h.2.2.1 h.2.2.2.1
      (finite_norm_index (IntermediateField.fixedField H) E j s h.1 h')
    have hr := (Nat.cast_le (α:=ℝ)).mpr hidx
    rw [Nat.cast_mul] at hr
    exact hr.trans (mul_le_mul h.2.2.2.2 h'.2.2.2.2 (by positivity) (by positivity))

end NumberField.Ramification.NormTower
