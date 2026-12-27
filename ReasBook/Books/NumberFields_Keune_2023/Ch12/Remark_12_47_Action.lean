/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_47_Degree

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open scoped Pointwise ValuativeRel WithZero
open ValuativeRel
variable {E : Type u} [Field E] {G : Type} [CommGroup G] [Fintype G] [MulSemiringAction G E]

open LocalField IsLocalRing
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

set_option maxHeartbeats 1200000 in
include G in
lemma local_action (F : Type v) [Field F] [Algebra F E] [IsGaloisGroup G F E]
    (v : Valuation E ℤᵐ⁰) [v.Compatible] (hv : Function.Surjective v)
    (u : Valuation F ℤᵐ⁰) [u.HasExtension v] :
    IsGaloisGroup (v.valuationSubring.decompositionSubgroup F) u.valuationSubring v.valuationSubring := by
  let D := v.valuationSubring.decompositionSubgroup F
  let B := v.valuationSubring
  let A := u.valuationSubring
  letI := IsGaloisGroup.finiteDimensional G F E
  letI := IsGaloisGroup.isGalois G F E
  let e : D ≃* (E ≃ₐ[F] E) :=
    MulEquiv.ofBijective D.subtype ⟨D.subtype_injective,fun g => ⟨⟨g,full_decomposition F v hv g (G := G)⟩,rfl⟩⟩
  haveI : IsGaloisGroup D F E := IsGaloisGroup.of_mulEquiv e (fun _ _ => rfl)
  haveI : IsFractionRing B E := inferInstanceAs (IsFractionRing v.integer E)
  refine ⟨⟨fun {g h} he => ?_⟩,⟨fun g a b => ?_⟩,⟨fun b hb => ?_⟩⟩
  · apply e.injective
    ext x
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective B x
    rw [map_div₀,map_div₀]
    exact congrArg₂ (fun x y : E => x/y) (congrArg Subtype.val (he a)) (congrArg Subtype.val (he b))
  · apply Subtype.ext
    rw [Algebra.smul_def,Algebra.smul_def,smul_mul']
    exact congrArg (fun x : E => x * e g (b:E)) ((e g).commutes (a:F))
  · have h (g : D) : g • (b:E) = (b:E) := congrArg Subtype.val (hb g)
    obtain ⟨a,ha⟩ := IsGaloisGroup.isInvariant.isInvariant (A := F) (b:E) h
    have ht : u a ≤ 1 := by
      rw [← map_one u,← Valuation.HasExtension.val_map_le_iff u v,ha,map_one,map_one]
      exact b.property
    exact ⟨⟨a,ht⟩,Subtype.ext ha⟩

end NFLocal
