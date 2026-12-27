/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Rank

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma split {G H : Type*} [CommGroup G] [CommGroup H] (f : G →* H) (s : H →* G)
    (h : ∀ x, f (s x) = x) : Nonempty (G ≃* f.ker × H) := by
  let e : f.ker × H →* G :=
    { toFun := fun x => x.1.val * s x.2
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_mul_mul_comm] }
  have he (x : f.ker × H) : f (e x) = x.2 := by
    change f (x.1.val * s x.2) = _
    rw [map_mul,h,MonoidHom.mem_ker.mp x.1.property,one_mul]
  refine ⟨(MulEquiv.ofBijective e ⟨?_,?_⟩).symm⟩
  · intro x y hxy
    have ht := (he x).symm.trans ((congrArg f hxy).trans (he y))
    change x.1.val * s x.2 = y.1.val * s y.2 at hxy
    rw [ht] at hxy
    exact Prod.ext (Subtype.ext (mul_right_cancel hxy)) ht
  · intro x
    exact ⟨(⟨x / s (f x),by simp [MonoidHom.mem_ker,h]⟩,f x),div_mul_cancel _ _⟩

set_option maxHeartbeats 1500000 in
lemma split_val {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    Nonempty (Fˣ ≃* v.valuationSubringˣ × Multiplicative ℤ) := by
  let f : Fˣ →* Multiplicative ℤ :=
    { toFun := fun x => ofAdd (WithZero.log (v x))
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [Units.val_mul,map_mul,WithZero.log_mul ((map_ne_zero v).mpr x.ne_zero)
          ((map_ne_zero v).mpr y.ne_zero),ofAdd_add] }
  obtain ⟨a,ha⟩ := hv (WithZero.exp (1:ℤ))
  let t := Units.mk0 a (by intro he; rw [he,map_zero] at ha; exact WithZero.exp_ne_zero ha.symm)
  let s : Multiplicative ℤ →* Fˣ :=
    { toFun := fun x => t ^ x.toAdd
      map_one' := by simp
      map_mul' := by intro x y; simp [zpow_add] }
  have h (x) : f (s x) = x := by
    change ofAdd (WithZero.log (v ↑(t ^ x.toAdd))) = x
    rw [Units.val_zpow_eq_zpow_val,map_zpow₀,WithZero.log_zpow]
    simp [t,ha]
  obtain ⟨e⟩ := split f s h
  have he : f.ker = v.valuationSubring.unitGroup := by
    ext x
    rw [MonoidHom.mem_ker,Valuation.mem_unitGroup_iff]
    change ofAdd (WithZero.log (v x)) = (1 : Multiplicative ℤ) ↔ _
    constructor
    · intro hx
      change WithZero.log (v x) = 0 at hx
      rw [← WithZero.exp_log ((map_ne_zero v).mpr x.ne_zero),hx,WithZero.exp_zero]
    · intro hx; simp [hx]
  exact ⟨e.trans (MulEquiv.prodCongr ((MulEquiv.subgroupCongr he).trans
    v.valuationSubring.unitGroupMulEquiv) (MulEquiv.refl _))⟩

end NFUnits
