/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Depth

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma lattice (h : ∀ x : M, u (ofAdd x)-1 ∈ maximalIdeal A) :
    ∃ (L : Submodule ℤ_[p] M) (k : ℕ),
      (∀ x : M, x ∈ L ↔ (p:A)^2 ∣ u (ofAdd x)-1) ∧
      ∀ x : M, (p:ℤ_[p])^k • x ∈ L := by
  obtain ⟨k,hk⟩ := depth_bound (p := p) u h
  have add (x y : M) (hx : (p:A)^2 ∣ u (ofAdd x)-1) (hy : (p:A)^2 ∣ u (ofAdd y)-1) :
      (p:A)^2 ∣ u (ofAdd (x+y))-1 := by
    rw [ofAdd_add,map_mul,show u (ofAdd x)*u (ofAdd y)-1 =
      (u (ofAdd x)-1)*u (ofAdd y)+(u (ofAdd y)-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) hy
  let L : Submodule ℤ_[p] M :=
    { carrier := {x | (p:A)^2 ∣ u (ofAdd x)-1}
      zero_mem' := by simp
      add_mem' := fun {x y} => add x y
      smul_mem' := by
        intro z x hx
        obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k z)
        have hzx : z • x = (z.appr k : ℤ_[p]) • x + (p:ℤ_[p])^k • (b • x) := by
          rw [← mul_smul,← add_smul,← hb,add_sub_cancel]
        rw [hzx]
        refine add _ _ ?_ (hk _)
        rw [pow_smul]
        exact Dvd.dvd.trans hx (sub_one_dvd_pow_sub_one _ _) }
  exact ⟨L,k,fun _ => Iff.rfl,hk⟩

set_option maxHeartbeats 1500000 in
lemma separated [IsAdicComplete (maximalIdeal A) A] (hi : Function.Injective u)
    (h : ∀ x : M, u (ofAdd x)-1 ∈ maximalIdeal A) (L : Submodule ℤ_[p] M) :
    IsHausdorff (maximalIdeal ℤ_[p]) L := by
  constructor
  intro x hx
  have hzero : u (ofAdd (x:M)) - 1 = 0 := by
    apply IsHausdorff.haus' (I := maximalIdeal A)
    intro n
    have hn := (mod_mem L n x).mp (SModEq.zero.mp (hx n))
    obtain ⟨y,rfl⟩ := hn
    apply SModEq.zero.mpr
    simp only [← Ideal.one_eq_top,smul_eq_mul,mul_one,Submodule.coe_smul_of_tower]
    rw [← Nat.cast_pow,pow_smul]
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (depth_gain (p := p) _ (h y) n)
  apply Subtype.ext
  exact ofAdd.injective (hi ((sub_eq_zero.mp hzero).trans u.map_one.symm))

set_option maxHeartbeats 1500000 in
lemma torsion_free (hi : Function.Injective u) (L : Submodule ℤ_[p] M)
    (hd : ∀ x : M, x ∈ L ↔ (p:A)^2 ∣ u (ofAdd x)-1) : IsTorsionFree ℤ_[p] L := by
  have hj (x : L) (h : (p:ℤ_[p]) • x = 0) : x = 0 := by
    have he : u (ofAdd (x:M)) ^ p = 1 := by
      rw [← pow_smul]
      change u (ofAdd (( (p:ℤ_[p]) • x : L) : M)) = 1
      rw [h];simp
    apply Subtype.ext
    exact ofAdd.injective (hi ((no_kernel _ ((hd x).mp x.property) he).trans u.map_one.symm))
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro r x hr
  by_cases h : r = 0
  · exact Or.inl h
  right
  have ha : (p:ℤ_[p]) ^ r.valuation • x = 0 := by
    rw [PadicInt.unitCoeff_spec h,mul_smul] at hr
    exact (PadicInt.unitCoeff h).isUnit.smul_eq_zero.mp hr
  generalize r.valuation = n at ha
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ',mul_smul] at ha
    exact ih (hj _ ha)

end NFUnits
