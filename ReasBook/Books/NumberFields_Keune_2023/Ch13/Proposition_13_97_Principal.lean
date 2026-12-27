/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Signs
public import NumberFields_Keune_2023.Ch13.Lemma_13_58
public import Mathlib.GroupTheory.QuotientGroup.Finite

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

def ordinary : M.RayClassGroup →* ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸
    (toPrincipalIdeal (𝓞 K) K).range) :=
  QuotientGroup.lift _
    ((QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range).comp M.coprimeSubgroup.subtype) (by
      intro z hz
      apply (QuotientGroup.eq_one_iff _).mpr
      obtain ⟨x,_,hx⟩ := (show z.val ∈ M.raySubgroup from hz)
      exact ⟨x,hx⟩)

set_option maxHeartbeats 1300000 in
lemma represent (C : (ordinary M).ker) :
    ∃ (a : 𝓞 K) (x : Kˣ) (_ : (x:K) = a)
      (h : toPrincipalIdeal (𝓞 K) K x ∈ M.coprimeSubgroup),
      RayClassGroup.mk M ⟨toPrincipalIdeal (𝓞 K) K x,h⟩ = C.val := by
  obtain ⟨I,hI,he⟩ := RayClassGroup.mk_integral_surjective M C.val
  have hc : ClassGroup.mk0 I = 1 := by
    apply (ClassGroup.equiv K).injective
    rw [map_one,ClassGroup.equiv_mk0]
    have h : ordinary M C.val = 1 := C.property
    rw [← he] at h
    exact h
  obtain ⟨a,ha⟩ := (ClassGroup.mk0_eq_one_iff I.property).mp hc
  change I.val = Ideal.span {a} at ha
  have h0 : a ≠ 0 := by
    intro h
    apply nonZeroDivisors.ne_zero I.property
    rw [ha,h,Ideal.span_singleton_zero]
    rfl
  let x := Units.mk0 (algebraMap (𝓞 K) K a) (fun h => h0 (IsFractionRing.injective (𝓞 K) K (h.trans (map_zero _).symm)))
  have hx : toPrincipalIdeal (𝓞 K) K x = FractionalIdeal.mk0 K I := by
    apply Units.ext
    rw [coe_toPrincipalIdeal]
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a) =
      (I.val : FractionalIdeal (𝓞 K)⁰ K)
    rw [ha,FractionalIdeal.coeIdeal_span_singleton]
  refine ⟨a,x,rfl,hx.symm ▸ hI,?_⟩
  rw [← he]
  exact congrArg (RayClassGroup.mk M) (Subtype.ext hx)

end NumberField.Modulus.NFRay
