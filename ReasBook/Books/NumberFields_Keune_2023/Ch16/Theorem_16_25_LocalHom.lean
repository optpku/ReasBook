/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Simultaneous

@[expose] public noncomputable section
universe u v w
open scoped nonZeroDivisors WithZero
open IntermediateField Topology Filter Module IsLocalRing
namespace LocalField.NFArithmetic
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
open NFArtin
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (ValuativeRel.valuation K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (ValuativeRel.valuation K)
local notation "q[" K "]" => Nat.card κ[K]
local notation "𝓝[" K "," L "]" => Units.map (Algebra.norm K : L →* K)
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => AlgebraicClosure F
local notation "𝓘" => IntermediateField F (AlgebraicClosure F)
open scoped IsMulCommutative
variable [CharZero F] (E : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F E] [IsAbelianGalois F E]

lemma value_one_iff (a : Fˣ) : value E a = 1 ↔ a ∈ Algebra.normGroup F E := by
  obtain ⟨d,hd,h⟩ := scale E a
  obtain ⟨θ,_,hn,hθ,_⟩ := simultaneous E d hd
  rw [← hθ a d dvd_rfl h,hn]

lemma value_mul (a b : Fˣ) : value E (a*b) = value E a * value E b := by
  obtain ⟨d,hd,h⟩ := scale E a
  obtain ⟨e,he,h'⟩ := scale E b
  obtain ⟨f,hf,h''⟩ := scale E (a*b)
  obtain ⟨θ,_,_,hθ,_⟩ := simultaneous E (d*e*f) (Nat.mul_pos (Nat.mul_pos hd he) hf)
  rw [← hθ a d (dvd_mul_of_dvd_left (dvd_mul_right d e) f) h,
    ← hθ b e (dvd_mul_of_dvd_left (dvd_mul_left e d) f) h',
    ← hθ (a*b) f (dvd_mul_left f _) h'',map_mul]

/-- Finite arithmetic reciprocity on an actual subfield of the chosen closure. -/
def onLayer : Fˣ →* Gal(E/F) where
  toFun := value E
  map_one' := (value_one_iff E 1).mpr (Subgroup.one_mem _)
  map_mul' := value_mul E

lemma onLayer_ker : (onLayer E).ker = Algebra.normGroup F E :=
  Subgroup.ext fun x => value_one_iff E x

lemma onLayer_surjective : Function.Surjective (onLayer E) := by
  obtain ⟨θ,hs,hn,_⟩ := NFNormOrder.all_kernels F E
  have h : θ.ker = Algebra.normGroup F E := Subgroup.ext hn
  apply MonoidHom.range_eq_top.mp
  rw [← Subgroup.card_eq_iff_eq_top, ← Subgroup.index_ker, onLayer_ker, ← h,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]

lemma onLayer_restrict (K : 𝓘) [FiniteDimensional F K] [IsAbelianGalois F K]
    (h : K ≤ E) (a : Fˣ) : restrictAlong (IntermediateField.inclusion h) (onLayer E a) =
      onLayer K a := by
  obtain ⟨d,hd,hd'⟩ := scale E a
  obtain ⟨e,he,he'⟩ := scale K a
  obtain ⟨θ,_,_,hθ,hθ'⟩ := simultaneous E (d*e) (Nat.mul_pos hd he)
  change restrictAlong (IntermediateField.inclusion h) (value E a) = value K a
  rw [← hθ a d (dvd_mul_right _ _) hd']
  exact hθ' K h a e (dvd_mul_left _ _) he'

end LocalField.NFArithmetic
