/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Kernel
public import Mathlib.Algebra.Group.Equiv.TypeTags

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma units [Finite (ResidueField A)] [Algebra ℤ_[p] A] [IsTorsionFree ℤ_[p] A]
    [IsAdicComplete (maximalIdeal A) A]
    [Module ℤ_[p] (Additive (Units.map (residue A).toMonoidHom).ker)] :
    ∃ H : Subgroup Aˣ, Finite H ∧
      Nonempty (Aˣ ≃* H × Multiplicative (Fin (finrank ℤ_[p] A) → ℤ_[p])) := by
  let T := (Units.map (residue A).toMonoidHom).ker
  let u := (Units.coeHom A).comp (T.subtype.comp (MulEquiv.multiplicativeAdditive T).toMonoidHom)
  have hi : Function.Injective u := fun _ _ h =>
    (MulEquiv.multiplicativeAdditive T).injective (Subtype.ext (Units.ext h))
  have h (x : Additive T) : u (ofAdd x)-1 ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero]
    exact congrArg (fun z : (ResidueField A)ˣ => z.val) (MonoidHom.mem_ker.mp x.toMul.property)
  have hs (a : A) (ha : a-1 ∈ maximalIdeal A) : ∃ x : Additive T, u (ofAdd x) = a := by
    rw [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at ha
    have hu := (residue_ne_zero_iff_isUnit a).mp (by simp [ha])
    exact ⟨Additive.ofMul ⟨hu.unit,MonoidHom.mem_ker.mpr (Units.ext ha)⟩,rfl⟩
  obtain ⟨L,k,hd,hk⟩ := lattice (p := p) u h
  obtain ⟨hfin,ht,hr⟩ := NFUnits.rank u hi h hs L hd
  letI := hfin
  letI := ht
  obtain ⟨f,s,hfs,hkern⟩ := project L hr k hk
  exact lift_split f s hfs k hkern

end NFUnits
