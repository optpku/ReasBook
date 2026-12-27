/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Group
public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Lifting
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma lift_split [Finite (ResidueField A)] {B : Type*} [AddCommGroup B] [Module ℤ_[p] B]
    [Module ℤ_[p] (Additive (Units.map (residue A).toMonoidHom).ker)]
    (f : Additive (Units.map (residue A).toMonoidHom).ker →ₗ[ℤ_[p]] B)
    (s : B →ₗ[ℤ_[p]] Additive (Units.map (residue A).toMonoidHom).ker)
    (hfs : ∀ y, f (s y) = y) (k : ℕ) (hk : ∀ x, f x = 0 → (p : ℤ_[p]) ^ k • x = 0) :
    ∃ H : Subgroup Aˣ, Finite H ∧ Nonempty (Aˣ ≃* H × Multiplicative B) := by
  let ρ := Units.map (residue A).toMonoidHom
  let r := Nat.card (ResidueField A)ˣ
  have hr : IsUnit (r : ℤ_[p]) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast]
    intro h
    have h0 := congrArg (PadicInt.residueField (p := p)) h
    rw [map_natCast,map_zero,CharP.cast_eq_zero_iff _ p] at h0
    have hh := (CharP.cast_eq_zero_iff (ResidueField A) p r).mpr h0
    rw [show r = _ from Nat.card_units (ResidueField A)] at hh
    exact (NFLift.unit_card (ResidueField A)).ne_zero hh
  let π : Aˣ →* ρ.ker :=
    { toFun := fun x => ⟨x^r,by rw [MonoidHom.mem_ker,map_pow]; exact pow_card_eq_one'⟩
      map_one' := Subtype.ext (one_pow _)
      map_mul' := fun x y => Subtype.ext (mul_pow x y r) }
  let g : Aˣ →* Multiplicative B :=
    { toFun := fun x => ofAdd (f (Additive.ofMul (π x)))
      map_one' := by simp
      map_mul' := by intro x y; simp }
  let c := (↑(hr.unit⁻¹) : ℤ_[p])
  let t : Multiplicative B →* Aˣ :=
    { toFun := fun y => (s (c • y.toAdd)).toMul.val
      map_one' := by rw [toAdd_one,smul_zero,map_zero,toMul_zero]; rfl
      map_mul' := by intro x y; rw [toAdd_mul,smul_add,map_add,toMul_add]; rfl }
  have h (y : Multiplicative B) : g (t y) = y := by
    have hm (z : ρ.ker) : π z.val = z ^ r := Subtype.ext rfl
    change ofAdd (f (Additive.ofMul (π (s (c • y.toAdd)).toMul.val))) = y
    rw [hm,ofMul_pow,ofMul_toMul,map_nsmul,hfs,
      ← Nat.cast_smul_eq_nsmul ℤ_[p],smul_smul,show (r:ℤ_[p])*c = 1 from hr.unit.val_inv,
      one_smul,ofAdd_toAdd]
  refine ⟨g.ker,?_,split g t h⟩
  haveI : NeZero (r*p^k) := ⟨mul_ne_zero (Nat.card_pos (α := (ResidueField A)ˣ)).ne'
    (pow_ne_zero k hp.out.ne_zero)⟩
  have he (x : g.ker) : x.val ∈ rootsOfUnity (r*p^k) A := by
    rw [mem_rootsOfUnity,pow_mul]
    have hz := hk (Additive.ofMul (π x.val)) (congrArg toAdd (MonoidHom.mem_ker.mp x.property))
    rw [← Nat.cast_pow,Nat.cast_smul_eq_nsmul,← ofMul_pow] at hz
    exact congrArg (fun z : Additive ρ.ker => z.toMul.val) hz
  exact Finite.of_injective (fun x : g.ker => (⟨x.val,he x⟩ : rootsOfUnity (r*p^k) A))
    (fun x y hxy => Subtype.ext (congrArg (fun z : rootsOfUnity (r*p^k) A => z.val) hxy))

end NFUnits
