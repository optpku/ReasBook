/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Index

@[expose] public section
namespace NumberField.Ramification.NormTower

/-- The index estimate for a composite of two filtered homomorphisms.
The nonzero condition records finiteness of the intermediate quotient. -/
lemma index_step {A B : Type*} [CommGroup A] [CommGroup B]
    (f : B →* A) (U U' : Subgroup A) (V V' D : Subgroup B) (hU : U' ≤ U)
    (hD : D ≤ V) (h₀ : V.map f ≤ U) (h₁ : V'.map f ≤ U') (hfin : (V' ⊔ D).relIndex V ≠ 0) :
    (U' ⊔ D.map f).relIndex U ≤ (U' ⊔ V.map f).relIndex U * (V' ⊔ D).relIndex V := by
  let Z := U' ⊔ D.map f
  let Y := U' ⊔ V.map f
  have hd : D.map f ≤ V.map f := Subgroup.map_mono hD
  have hzy : Z ≤ Y := sup_le_sup_left hd _
  have hy : Y ≤ U := sup_le hU h₀
  have hsup : Z ⊔ V.map f = Y := by
    dsimp [Z,Y]
    rw [sup_assoc,sup_of_le_right hd]
  have hle : V' ⊔ D ≤ Z.comap f := by
    apply sup_le
    · exact (Subgroup.map_le_iff_le_comap).mp (h₁.trans le_sup_left)
    · exact (Subgroup.map_le_iff_le_comap).mp le_sup_right
  have ha : Z.relIndex Y ≤ (V' ⊔ D).relIndex V := by
    rw [← hsup,Subgroup.relIndex_sup_left,← Subgroup.relIndex_comap]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hfin) (Subgroup.relIndex_dvd_of_le_left V hle)
  change Z.relIndex U ≤ Y.relIndex U * _
  rw [← Subgroup.relIndex_mul_relIndex Z Y U hzy hy,mul_comm]
  exact Nat.mul_le_mul_left _ ha

end NumberField.Ramification.NormTower
