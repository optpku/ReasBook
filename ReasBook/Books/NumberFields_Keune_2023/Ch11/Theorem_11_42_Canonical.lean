/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Units
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma canonical {G H B : Type*} [CommGroup G] [CommGroup H] [CommGroup B]
    [Finite H] [IsMulTorsionFree B] (e : G ≃* H × B) :
    Nonempty (CommGroup.torsion G ≃* H) := by
  have h (x : CommGroup.torsion G) : (e x.val).2 = 1 := by
    obtain ⟨n,hn,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (show IsOfFinOrder x.val from x.property)
    apply (isOfFinOrder_iff_eq_one _).mp
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
    simpa [map_pow] using congrArg (fun y => (e y).2) hx
  have ht (y : H) : e.symm (y,1) ∈ CommGroup.torsion G := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card H,Nat.card_pos,?_⟩
    rw [← map_pow,Prod.pow_mk,pow_card_eq_one',one_pow]
    exact map_one _
  refine ⟨{ toFun := fun x => (e x.val).1
            invFun := fun y => ⟨e.symm (y,1),ht y⟩
            left_inv := fun x => Subtype.ext (by simp [← h x])
            right_inv := fun y => by simp
            map_mul' := fun x y => by simp }⟩

set_option maxHeartbeats 1500000 in
lemma cyclic {F : Type*} [Field F] [Finite (CommGroup.torsion Fˣ)] :
    Nonempty (CommGroup.torsion Fˣ ≃* Multiplicative (ZMod (Nat.card (CommGroup.torsion Fˣ)))) := by
  let T := CommGroup.torsion Fˣ
  letI : NeZero (Nat.card T) := ⟨Nat.card_pos.ne'⟩
  have ht : T ≤ rootsOfUnity (Nat.card T) F := by
    intro x hx
    rw [mem_rootsOfUnity]
    exact congrArg (fun t : T => t.val) (pow_card_eq_one' (x := (⟨x,hx⟩ : T)))
  exact ⟨(zmodCyclicMulEquiv (isCyclic_of_injective (Subgroup.inclusion ht)
    (Subgroup.inclusion_injective ht))).symm⟩

end NFUnits
