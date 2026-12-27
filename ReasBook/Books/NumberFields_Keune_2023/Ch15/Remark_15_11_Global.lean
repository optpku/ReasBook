/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_9_CharacterTransport
public import NumberFields_Keune_2023.Ch14.Corollary_14_60_Dual

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFTransport
open Modulus NFChange ArtinAtModulus NFReciprocity
set_option backward.isDefEq.respectTransparency false
variable {K F : Type u} [Field K] [Field F] [NumberField K] [NumberField F]

open Modulus.DirichletChar
lemma back_ray (e : K ≃+* F) (m : Modulus K) :
    (m.mapEquiv e).raySubgroup ≤ m.raySubgroup.comap (ideals e.symm).toMonoidHom := by
  intro a ha
  have h := ray e.symm (m.mapEquiv e) ((m.mapEquiv e).mapEquiv e.symm)
    rfl (fun _ hv => hv) a ha
  rw [Modulus.back] at h
  exact h

def back_class (e : K ≃+* F) (m : Modulus K) :
    (m.mapEquiv e).RayClassGroup →* m.RayClassGroup :=
  QuotientGroup.lift _ ((RayClassGroup.mk m).comp (primeToSubgroupInv e m)) (by
    intro a ha
    exact (QuotientGroup.eq_one_iff _).mpr (back_ray e m ha))

lemma mono (e : K ≃+* F) {m n : Modulus K} (h : m ≤ n) :
    m.mapEquiv e ≤ n.mapEquiv e :=
  ⟨Ideal.dvd_iff_le.mpr (Ideal.map_mono (Ideal.dvd_iff_le.mp h.1)),fun _ hv => h.2 hv⟩

set_option maxHeartbeats 2000000 in
def limit (e : K ≃+* F) : rayClassLimit F →* rayClassLimit K where
  toFun x := ⟨fun m => back_class e m (x.val (m.mapEquiv e)),by
    intro m n h
    change RayClassGroup.transition h (back_class e n (x.val (n.mapEquiv e))) =
      back_class e m (x.val (m.mapEquiv e))
    rw [← x.property (mono e h)]
    obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (x.val (n.mapEquiv e))
    rw [← ha]
    rfl⟩
  map_one' := Subtype.ext (funext fun m => map_one (back_class e m))
  map_mul' x y := Subtype.ext (funext fun m => map_mul (back_class e m) _ _)

lemma level_apply (e : K ≃+* F) (m : Modulus K) (ψ : DirichletChar K m) :
    (rayCharacterPullback m ψ).comp (limit e) =
      rayCharacterPullback (m.mapEquiv e) (ψ.mapEquiv e) := by
  apply MonoidHom.ext
  intro x
  change ψ (back_class e m (x.val (m.mapEquiv e))) = ψ.mapEquiv e (x.val (m.mapEquiv e))
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (x.val (m.mapEquiv e))
  rw [← ha]
  rfl

def push (e : K ≃+* F) : globalRayCharacters K →* globalRayCharacters F where
  toFun χ := ⟨χ.val.comp (limit e),by
    obtain ⟨m,ψ,hψ⟩ := χ.property
    exact ⟨m.mapEquiv e,ψ.mapEquiv e,(level_apply e m ψ).symm.trans
      (congrArg (fun f : rayClassLimit K →* ℂˣ => f.comp (limit e)) hψ)⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma same {a b : Modulus K} (h : a = b) (χ : DirichletChar K a) (ψ : DirichletChar K b)
    (he : ∀ (I : a.coprimeSubgroup) (J : b.coprimeSubgroup), I.val = J.val →
      χ (RayClassGroup.mk a I) = ψ (RayClassGroup.mk b J)) :
    rayCharacterPullback a χ = rayCharacterPullback b ψ := by
  subst b
  apply congrArg (rayCharacterPullback a)
  apply MonoidHom.ext
  intro z
  obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective z
  exact he I I rfl

set_option maxHeartbeats 2000000 in
lemma push_inverse (e : K ≃+* F) (χ : globalRayCharacters K) :
    push e.symm (push e χ) = χ := by
  apply Subtype.ext
  obtain ⟨m,ψ,hψ⟩ := χ.property
  change (χ.val.comp (limit e)).comp (limit e.symm) = χ.val
  rw [← hψ,level_apply,level_apply]
  apply same (Modulus.back e m)
  intro I J h
  change ψ (RayClassGroup.mk m (primeToSubgroupInv e m
    (primeToSubgroupInv e.symm (m.mapEquiv e) I))) = _
  have he : primeToSubgroupInv e m (primeToSubgroupInv e.symm (m.mapEquiv e) I) = J :=
    Subtype.ext ((inverse e I.val).trans h)
  rw [he]

def globalEquiv (e : K ≃+* F) : globalRayCharacters K ≃* globalRayCharacters F :=
  { push e with invFun := push e.symm
                left_inv := push_inverse e
                right_inv := push_inverse e.symm }
end NumberField.NFTransport
