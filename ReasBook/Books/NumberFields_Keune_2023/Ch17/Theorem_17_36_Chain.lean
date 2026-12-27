/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_36_Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Set

set_option maxHeartbeats 1500000 in
lemma equal_of_left {f g d : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ x, HasDerivWithinAt f (d x) (Iic x) x)
    (h₂ : ∀ x, HasDerivWithinAt g (d x) (Iic x) x) (h0 : f 0 = g 0) (x : ℝ) :
    f x = g x := by
  let u := (f-g) ∘ (fun y : ℝ => -y)
  have hc : Continuous u := (hf.sub hg).comp continuous_neg
  have hu (y : ℝ) : HasDerivWithinAt u 0 (Ici y) y := by
    have hd : HasDerivWithinAt (f-g) 0 (Iic (-y)) (-y) := by
      simpa only [sub_self] using (h₁ (-y)).sub (h₂ (-y))
    have hm : MapsTo (fun z : ℝ => -z) (Ici y) (Iic (-y)) :=
      fun z h => show -z ≤ -y from neg_le_neg (show y ≤ z from h)
    simpa only [zero_mul] using hd.comp y (hasDerivAt_id' y).neg.hasDerivWithinAt hm
  have hk := constant_of_has_deriv_right_zero (a:=min (-x) 0) (b:=max (-x) 0)
    hc.continuousOn (fun y _ => hu y)
  have he := (hk (-x) ⟨min_le_left _ _,le_max_left _ _⟩).trans
    (hk 0 ⟨min_le_right _ _,le_max_right _ _⟩).symm
  simpa [u,h0,sub_eq_zero] using he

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
lemma composition (x : ℝ) :
    herbrandPhi F E x = herbrandPhi F (IntermediateField.fixedField H) (herbrandPhi (IntermediateField.fixedField H) E x) := by
  refine equal_of_left (g:=herbrandPhi F (IntermediateField.fixedField H) ∘ herbrandPhi (IntermediateField.fixedField H) E)
    (herbrandPhi_continuous F E)
    ((herbrandPhi_continuous F (IntermediateField.fixedField H)).comp (herbrandPhi_continuous (IntermediateField.fixedField H) E))
    (left_derivative F E) (fun y => ?_) ?_ x
  · have hm : MapsTo (herbrandPhi (IntermediateField.fixedField H) E) (Iic y) (Iic (herbrandPhi (IntermediateField.fixedField H) E y)) :=
      fun _ h => (herbrandPhi_strictMono (IntermediateField.fixedField H) E).monotone h
    rw [← ratio F E H y]
    exact (left_derivative F (IntermediateField.fixedField H) _).comp y (left_derivative (IntermediateField.fixedField H) E y) hm
  · rw [Function.comp_apply,phi_zero,phi_zero,phi_zero]

end NumberField.Ramification.Restriction
