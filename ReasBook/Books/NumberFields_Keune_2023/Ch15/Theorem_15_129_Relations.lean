/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_129_Adjoint

@[expose] public noncomputable section
universe u v w
open scoped Pointwise
open Module Finset
namespace Subgroup.NFTransfer
set_option backward.isDefEq.respectTransparency false
variable {G : Type u} [Group G] [Fintype G] {R : Type v} [CommRing R]
  {M : Type w} [AddCommGroup M] [Module R M]

set_option maxHeartbeats 2000000 in
/-- Augment the coefficients of all relations on the crossed homomorphism. -/
def relations (ε : R →+* ℤ) (d : G → M) : AddSubgroup (G → ℤ) where
  carrier := {v | ∃ a : G → R, (∀ i, ε (a i) = v i) ∧ ∑ i, a i • d i = 0}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro u v ⟨a,ha,h⟩ ⟨b,hb,k⟩
    refine ⟨a+b,fun i => by simp [ha,hb],?_⟩
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,h,k,add_zero]
  neg_mem' := by
    rintro v ⟨a,ha,h⟩
    exact ⟨-a,fun i => by simp [ha],by simp [Finset.sum_neg_distrib,h]⟩

open scoped Classical in
lemma basic_relation (ε : R →+* ℤ) (d : G → M) (t : G → R)
    (he : ∀ g, ε (t g) = 1) (hd : ∀ g h, d (g * h) = d g + t g • d h) (g h : G) :
    Pi.single (g*h) (1 : ℤ) - (Pi.single g 1 + Pi.single h 1) ∈ relations ε d := by
  refine ⟨Pi.single (g*h) 1 - (Pi.single g 1 + Pi.single h (t g)),?_,?_⟩
  · intro i
    simp [Pi.single_apply,apply_ite ε,he]
  · simp [Pi.single_apply,sub_smul,add_smul,ite_smul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,hd]

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- The basis vectors in the lattice quotient come from the generators of G.
Thus the abelianization maps onto this quotient. -/
lemma covers (P : AddSubgroup (G → ℤ))
    (hp : ∀ g h : G, Pi.single (g*h) (1 : ℤ) - (Pi.single g 1 + Pi.single h 1) ∈ P) :
    ∃ f : Abelianization G →* Multiplicative ((G → ℤ) ⧸ P), Function.Surjective f := by
  let q := QuotientAddGroup.mk' P
  let b (g : G) : G → ℤ := Pi.single g (1 : ℤ)
  have he (g h : G) : q (b (g*h)) = q (b g) + q (b h) := by
    have hz : q (b (g*h) - (b g + b h)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (hp g h)
    rwa [map_sub,map_add,sub_eq_zero] at hz
  let f : G →* Multiplicative ((G → ℤ) ⧸ P) :=
    { toFun := fun g => Multiplicative.ofAdd (q (b g))
      map_one' := by
        have h := he 1 1
        rw [one_mul] at h
        exact congrArg Multiplicative.ofAdd (add_left_cancel (h.symm.trans (add_zero _).symm))
      map_mul' := fun g h => congrArg Multiplicative.ofAdd (he g h) }
  refine ⟨Abelianization.lift f,?_⟩
  intro y
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk'_surjective P y.toAdd
  have hs : ∑ g, v g • b g = v := by
    ext i
    simp [b,Finset.sum_apply,Pi.single_apply]
  refine ⟨∏ g, (Abelianization.of g) ^ (v g),?_⟩
  rw [map_prod]
  simp only [map_zpow,Abelianization.lift_apply_of]
  change ∏ g, Multiplicative.ofAdd (q (b g)) ^ (v g) = y
  simp only [← ofAdd_zsmul,← ofAdd_sum,← map_zsmul,
    ← map_sum,hs,show q v = y.toAdd from hv,ofAdd_toAdd]

end Subgroup.NFTransfer
