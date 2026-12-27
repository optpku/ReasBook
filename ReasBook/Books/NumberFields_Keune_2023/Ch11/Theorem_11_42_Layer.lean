/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Lattice

@[expose] public noncomputable section
namespace NFUnits
open IsLocalRing Module Multiplicative
open scoped Pointwise WithZero
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [IsDiscreteValuationRing A] [CharP (ResidueField A) p]
  {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (u : Multiplicative M →* A)

set_option maxHeartbeats 1500000 in
lemma layer [IsAdicComplete (maximalIdeal A) A]
    (hi : Function.Injective u)
    (hs : ∀ a : A, a-1 ∈ maximalIdeal A → ∃ x : M, u (ofAdd x) = a)
    (L : Submodule ℤ_[p] M) (hd : ∀ x : M, x ∈ L ↔ (p:A)^2 ∣ u (ofAdd x)-1) :
    Nonempty ((L ⧸ ((maximalIdeal ℤ_[p]) • (⊤ : Submodule ℤ_[p] L))) ≃+
      (A ⧸ Ideal.span {(p:A)})) := by
  classical
  let I := Ideal.span {(p:A)}
  have he (x : L) : ∃ a : A, u (ofAdd (x:M)) - 1 = (p:A)^2 * a :=
    (hd _).mp x.property
  choose c hc using he
  have hp0 : (p:A) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul (x y : L) : c (x+y) = c x + c y + (p:A)^2*c x*c y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    rw [← hc,Submodule.coe_add,ofAdd_add,map_mul,
      sub_eq_iff_eq_add.mp (hc x),sub_eq_iff_eq_add.mp (hc y)]
    ring
  let r := Ideal.Quotient.mk I
  have hr : r (p:A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  let f : L →+ A ⧸ I := AddMonoidHom.mk' (fun x => r (c x))
    (by intro x y; simp [hmul,hr])
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hh : 1+(p:A)^2*b-1 ∈ maximalIdeal A := by
      rw [add_sub_cancel_left]
      exact (maximalIdeal A).mul_mem_right _ ((maximalIdeal A).mem_of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0)) (p_mem A))
    obtain ⟨x,hx⟩ := hs _ hh
    let y : L := ⟨x,(hd x).mpr (by rw [hx,add_sub_cancel_left]; exact dvd_mul_right _ _)⟩
    have hy : c y = b := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      rw [← hc];change u (ofAdd x)-1 = _;rw [hx,add_sub_cancel_left]
    exact ⟨y,congrArg r hy⟩
  let N := (maximalIdeal ℤ_[p]) • (⊤ : Submodule ℤ_[p] L)
  have hk : f.ker = N.toAddSubgroup := by
    ext x
    change r (c x) = 0 ↔ x ∈ (maximalIdeal ℤ_[p]) • (⊤ : Submodule ℤ_[p] L)
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,
      ← pow_one (maximalIdeal ℤ_[p]), mod_mem, pow_one]
    constructor
    · rintro ⟨z,hz⟩
      have ht : (p:A)^3 ∣ u (ofAdd (x:M))-1 := by
        rw [hc,hz,← mul_assoc,← pow_succ];exact dvd_mul_right _ _
      obtain ⟨a,ha,hdv⟩ := DVRRoot.deep_root hp.out (p_mem A) _ ht
      have ha' : a-1 ∈ maximalIdeal A :=
        (maximalIdeal A).mem_of_dvd ((dvd_pow_self (p:A) (by decide : 2 ≠ 0)).trans hdv) (p_mem A)
      obtain ⟨y,hy⟩ := hs _ ha'
      refine ⟨⟨y,(hd _).mpr (hy.symm ▸ hdv)⟩,?_⟩
      apply Subtype.ext
      apply ofAdd.injective
      apply hi
      change u (ofAdd ((p:ℤ_[p]) • y)) = _
      rw [pow_smul,hy,ha]
    · rintro ⟨y,rfl⟩
      obtain ⟨b,hb⟩ := first_order (u (ofAdd (y:M))) p
      have hh : (p:A)^2 * c ((p:ℤ_[p]) • y) =
          (p:A)^2 * (c y * ((p:A)+(p:A)^2*c y*b)) := by
        rw [← hc]
        change u (ofAdd ((p:ℤ_[p]) • (y:M))) - 1 = _
        rw [pow_smul,hb,hc];ring
      rw [mul_left_cancel₀ (pow_ne_zero 2 hp0) hh]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_refl _) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _)) _
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)⟩

end NFUnits
