/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_45_Card

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open LinearMap CategoryTheory
variable {R : Type} [CommRing R]
set_option maxHeartbeats 1200000 in
lemma card_complex (S : ShortComplex (ModuleCat.{u} R))
    {Q : Type*} [AddCommGroup Q] [Module R Q] (π : S.X₂ →ₗ[R] Q) (hs : Function.Surjective π)
    {Q' : Type*} [AddCommGroup Q'] [Module R Q'] (π' : S.X₃ →ₗ[R] Q')
    (st : ∀ x, π x = 0 → π' (S.g x) = 0)
    (ex : ∀ x, π x = 0 → S.g x = 0 → ∃ a, S.f a = x)
    (lift : ∀ x, π' (S.g x) = 0 → ∃ b, π b = 0 ∧ S.g b = S.g x) :
    Nat.card S.homology * (Nat.card (range (π.comp S.f.hom)) *
      Nat.card (range (π'.comp S.g.hom))) = Nat.card Q := by
  let k := ker S.g.hom

  let u := π.comp k.subtype
  let r := range S.moduleCatToCycles
  let v := π'.comp S.g.hom
  have hh : ker u ≤ ker r.mkQ := by
    intro x hx
    rw [Submodule.ker_mkQ]
    obtain ⟨a,ha⟩ := ex x.val hx x.property
    exact ⟨a,Subtype.ext ha⟩
  have hu := factor u r.mkQ hh
  have hu' : range (u.comp (ker r.mkQ).subtype) = range (π.comp S.f.hom) := by
    rw [Submodule.ker_mkQ]
    ext y
    constructor
    · rintro ⟨⟨_,a,rfl⟩,rfl⟩; exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩; exact ⟨⟨S.moduleCatToCycles a,⟨a,rfl⟩⟩,rfl⟩
  rw [hu',card_surj _ r.mkQ_surjective] at hu
  have hv := factor π v (show ker π ≤ ker v from fun x hx => st x hx)
  have hv' : range (π.comp (ker v).subtype) = range u := by
    ext y
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨b,hb,he⟩ := lift x hx
      refine ⟨⟨x-b,mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr he.symm)⟩,?_⟩
      exact (map_sub π x b).trans (by rw [hb,sub_zero];rfl)
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact ⟨⟨x,show π' (S.g.hom x) = 0 by rw [mem_ker.mp hx,map_zero]⟩,rfl⟩
  rw [card_surj π hs,hv',hu] at hv
  have he : Nat.card S.homology = Nat.card (↥k ⧸ r) :=
    Nat.card_congr S.moduleCatHomologyIso.toLinearEquiv.toEquiv
  rw [he,← mul_assoc,mul_comm (Nat.card (↥k ⧸ r))]
  exact hv.symm

end NFLocal
