/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_40
public import NumberFields_Keune_2023.Ch13.Proposition_13_35
import Mathlib.Tactic.Group
public import NumberFields_Keune_2023.Ch20.Remark_20_51_RayClassSystem
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Proposition 13.20 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

noncomputable abbrev rayClassGroupProjection {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    CommGrpCat.of 𝔫.RayClassGroup ⟶ CommGrpCat.of 𝔪.RayClassGroup :=
  CommGrpCat.ofHom (RayClassGroup.transition h)

/-- Normal form for `rayClassGroupProjection`: the bundled edge is `CommGrpCat.ofHom` of the
transition homomorphism `RayClassGroup.transition`. -/
theorem rayClassGroupProjection_def {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    rayClassGroupProjection h = CommGrpCat.ofHom (RayClassGroup.transition h) := rfl

private theorem transition_apply_comp {a b c : Modulus K} (hab : a ≤ b) (hbc : b ≤ c)
    (x : c.RayClassGroup) : RayClassGroup.transition hab (RayClassGroup.transition hbc x) =
      RayClassGroup.transition (hab.trans hbc) x := by
  obtain ⟨I,rfl⟩ := QuotientGroup.mk'_surjective (c.raySubgroup.subgroupOf c.coprimeSubgroup) x
  rfl

private theorem transition_surj {a b : Modulus K} (h : a ≤ b) :
    Function.Surjective (RayClassGroup.transition h) :=
  RayClassGroup.transition_surjective_of_dvd ((le_iff_dvd a b).1 h)

private theorem coprime_mono_of_le {a b : Modulus K} (h : a ≤ b) :
    b.coprimeSubgroup ≤ a.coprimeSubgroup := coprimeSubgroup_le ((le_iff_dvd a b).1 h)

private theorem coprime_join {m n : Modulus K} {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hm : J ∈ m.coprimeSubgroup) (hn : J ∈ n.coprimeSubgroup) : J ∈ (m ⊔ n).coprimeSubgroup := by
  intro p hp
  rw [finiteExponent_sup_eq, lt_max_iff] at hp
  exact hp.elim (hm p) (hn p)

private theorem rayClass_eq_of_mul_principal {m : Modulus K} (I J : m.coprimeSubgroup)
    (a : Kˣ) (ha : a ∈ m.oneModSubgroup) (h : J.val = I.val * toPrincipalIdeal (𝓞 K) K a) :
    RayClassGroup.mk m J = RayClassGroup.mk m I := by
  have hx : I⁻¹ * J ∈ m.raySubgroup.subgroupOf m.coprimeSubgroup := by
    change I.val⁻¹ * J.val ∈ m.raySubgroup
    rw [h, inv_mul_cancel_left]
    exact ⟨a,ha,rfl⟩
  have h' : RayClassGroup.mk m (I⁻¹ * J) = 1 := (QuotientGroup.eq_one_iff _).2 hx
  rw [map_mul, map_inv] at h'
  exact (inv_mul_eq_one.mp h').symm

private theorem rayClass_pair_lifts (m n : Modulus K) (x : m.RayClassGroup) (y : n.RayClassGroup)
    (hxy : RayClassGroup.transition (inf_le_left : m ⊓ n ≤ m) x =
      RayClassGroup.transition (inf_le_right : m ⊓ n ≤ n) y) :
    ∃ z : (m ⊔ n).RayClassGroup,
      RayClassGroup.transition (le_sup_left : m ≤ m ⊔ n) z = x ∧
      RayClassGroup.transition (le_sup_right : n ≤ m ⊔ n) z = y := by
  obtain ⟨x',hx'⟩ := transition_surj (le_sup_left : m ≤ m ⊔ n) x
  obtain ⟨y',hy'⟩ := transition_surj (le_sup_right : n ≤ m ⊔ n) y
  obtain ⟨I,hI⟩ := QuotientGroup.mk'_surjective
    ((m ⊔ n).raySubgroup.subgroupOf (m ⊔ n).coprimeSubgroup) x'
  obtain ⟨J,hJ⟩ := QuotientGroup.mk'_surjective
    ((m ⊔ n).raySubgroup.subgroupOf (m ⊔ n).coprimeSubgroup) y'
  change RayClassGroup.mk (m ⊔ n) I = x' at hI
  change RayClassGroup.mk (m ⊔ n) J = y' at hJ
  let I₀ : (m ⊓ n).coprimeSubgroup := ⟨I.val,coprime_mono_of_le (inf_le_left.trans le_sup_left) I.2⟩
  let J₀ : (m ⊓ n).coprimeSubgroup := ⟨J.val,coprime_mono_of_le (inf_le_right.trans le_sup_right) J.2⟩
  have hx : RayClassGroup.transition inf_le_left x = RayClassGroup.mk (m ⊓ n) I₀ := by
    rw [← hx', ← hI, transition_apply_comp, RayClassGroup.transition_mk]
  have hy : RayClassGroup.transition inf_le_right y = RayClassGroup.mk (m ⊓ n) J₀ := by
    rw [← hy', ← hJ, transition_apply_comp, RayClassGroup.transition_mk]
  rw [hx,hy] at hxy
  have hker : I₀⁻¹ * J₀ ∈ (m ⊓ n).raySubgroup.subgroupOf (m ⊓ n).coprimeSubgroup := by
    apply (QuotientGroup.eq_one_iff _).1
    change RayClassGroup.mk (m ⊓ n) (I₀⁻¹ * J₀) = 1
    rw [map_mul,map_inv,hxy,inv_mul_cancel]
  change I.val⁻¹ * J.val ∈ (m ⊓ n).raySubgroup at hker
  obtain ⟨α,hα,heq⟩ := hker
  rw [oneMod_inf_eq_sup] at hα
  obtain ⟨a,ha,b,hb,hab⟩ := Subgroup.mem_sup.mp hα
  have hprod : toPrincipalIdeal (𝓞 K) K a * toPrincipalIdeal (𝓞 K) K b = I.val⁻¹ * J.val := by
    rw [← map_mul,hab]; exact heq
  have ha₀ : toPrincipalIdeal (𝓞 K) K a ∈ m.coprimeSubgroup := oneModSubgroup_le_primeToSubgroup m ha
  have hb₀ : toPrincipalIdeal (𝓞 K) K b ∈ n.coprimeSubgroup := oneModSubgroup_le_primeToSubgroup n hb
  have hab₀ : toPrincipalIdeal (𝓞 K) K a * toPrincipalIdeal (𝓞 K) K b ∈ (m ⊔ n).coprimeSubgroup := by
    rw [hprod]; exact (m ⊔ n).coprimeSubgroup.mul_mem ((m ⊔ n).coprimeSubgroup.inv_mem I.2) J.2
  have ha₁ : toPrincipalIdeal (𝓞 K) K a ∈ n.coprimeSubgroup := by
    have h := n.coprimeSubgroup.mul_mem (coprime_mono_of_le le_sup_right hab₀)
      (n.coprimeSubgroup.inv_mem hb₀)
    rwa [mul_inv_cancel_right] at h
  let A : (m ⊔ n).coprimeSubgroup := ⟨toPrincipalIdeal (𝓞 K) K a,coprime_join ha₀ ha₁⟩
  refine ⟨RayClassGroup.mk (m ⊔ n) (I*A),?_,?_⟩
  · rw [RayClassGroup.transition_mk, ← hx', ← hI, RayClassGroup.transition_mk]
    apply rayClass_eq_of_mul_principal _ _ a ha
    rfl
  · rw [RayClassGroup.transition_mk, ← hy', ← hJ, RayClassGroup.transition_mk]
    apply rayClass_eq_of_mul_principal _ _ b⁻¹ (n.oneModSubgroup.inv_mem hb)
    change I.val * toPrincipalIdeal (𝓞 K) K a = J.val * toPrincipalIdeal (𝓞 K) K b⁻¹
    rw [map_inv]
    calc
      _ = I.val * (toPrincipalIdeal (𝓞 K) K a * toPrincipalIdeal (𝓞 K) K b) *
          (toPrincipalIdeal (𝓞 K) K b)⁻¹ := by group
      _ = _ := by rw [hprod]; group

theorem rayClassGroup_isPushout_of_inf_sup (𝔪₁ 𝔪₂ : Modulus K) :
    IsPushout
      (rayClassGroupProjection (le_sup_left : 𝔪₁ ≤ 𝔪₁ ⊔ 𝔪₂))
      (rayClassGroupProjection (le_sup_right : 𝔪₂ ≤ 𝔪₁ ⊔ 𝔪₂))
      (rayClassGroupProjection (inf_le_left : 𝔪₁ ⊓ 𝔪₂ ≤ 𝔪₁))
      (rayClassGroupProjection (inf_le_right : 𝔪₁ ⊓ 𝔪₂ ≤ 𝔪₂)) := by
  let f := rayClassGroupProjection (le_sup_left : 𝔪₁ ≤ 𝔪₁ ⊔ 𝔪₂)
  let g := rayClassGroupProjection (le_sup_right : 𝔪₂ ≤ 𝔪₁ ⊔ 𝔪₂)
  let u := rayClassGroupProjection (inf_le_left : 𝔪₁ ⊓ 𝔪₂ ≤ 𝔪₁)
  let v := rayClassGroupProjection (inf_le_right : 𝔪₁ ⊓ 𝔪₂ ≤ 𝔪₂)
  have sq : CommSq f g u v := by
    constructor
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro z
    change RayClassGroup.transition inf_le_left (RayClassGroup.transition le_sup_left z) =
      RayClassGroup.transition inf_le_right (RayClassGroup.transition le_sup_right z)
    rw [transition_apply_comp,transition_apply_comp]
  have hu : Function.Surjective u.hom := transition_surj inf_le_left
  have hv : Function.Surjective v.hom := transition_surj inf_le_right
  have makeDesc (s : PushoutCocone f g) : ∃ d : CommGrpCat.of (𝔪₁ ⊓ 𝔪₂).RayClassGroup ⟶ s.pt,
      u ≫ d = s.inl ∧ v ≫ d = s.inr := by
    have comp (x : 𝔪₁.RayClassGroup) (y : 𝔪₂.RayClassGroup) (h : u x = v y) :
        s.inl x = s.inr y := by
      obtain ⟨z,hz₁,hz₂⟩ := rayClass_pair_lifts 𝔪₁ 𝔪₂ x y h
      exact (congrArg s.inl hz₁).symm.trans ((congrArg (fun k : _ ⟶ s.pt ↦ k z) s.condition).trans (congrArg s.inr hz₂))
    have hker : u.hom.ker ≤ s.inl.hom.ker := by
      intro x hx
      change s.inl x = 1
      have h : u x = v 1 := by simpa [MonoidHom.mem_ker] using hx
      rw [comp x 1 h, map_one]
    let d := CommGrpCat.ofHom (u.hom.liftOfSurjective hu ⟨s.inl.hom,hker⟩)
    have hd : u ≫ d = s.inl := by
      apply CommGrpCat.hom_ext
      apply MonoidHom.ext
      intro x
      change (u.hom.liftOfSurjective hu ⟨s.inl.hom,hker⟩) (u.hom x) = s.inl.hom x
      simp only [MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
    have he : v ≫ d = s.inr := by
      apply CommGrpCat.hom_ext
      apply MonoidHom.ext
      intro y
      obtain ⟨x,hx⟩ := hu (v y)
      change d (v y) = s.inr y
      rw [← hx]
      exact (congrArg (fun k : _ ⟶ s.pt ↦ k x) hd).trans (comp x y hx)
    exact ⟨d,hd,he⟩
  refine ⟨sq,⟨?_⟩⟩
  refine PushoutCocone.IsColimit.mk _ (fun s ↦ (makeDesc s).choose) ?_ ?_ ?_
  · intro s; exact (makeDesc s).choose_spec.1
  · intro s; exact (makeDesc s).choose_spec.2
  · intro s d hd _
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hu y
    exact (congrArg (fun k : _ ⟶ s.pt ↦ k x) hd).trans
      (congrArg (fun k : _ ⟶ s.pt ↦ k x) (makeDesc s).choose_spec.1).symm

theorem exists_rayClassGroup_transition_eq (𝔪₁ 𝔪₂ : Modulus K)
    (x₁ : 𝔪₁.RayClassGroup) (x₂ : 𝔪₂.RayClassGroup) :
    RayClassGroup.transition (inf_le_left : 𝔪₁ ⊓ 𝔪₂ ≤ 𝔪₁) x₁ =
      RayClassGroup.transition (inf_le_right : 𝔪₁ ⊓ 𝔪₂ ≤ 𝔪₂) x₂ ↔
    ∃ x : (𝔪₁ ⊔ 𝔪₂).RayClassGroup,
      RayClassGroup.transition (le_sup_left : 𝔪₁ ≤ 𝔪₁ ⊔ 𝔪₂) x = x₁ ∧
        RayClassGroup.transition (le_sup_right : 𝔪₂ ≤ 𝔪₁ ⊔ 𝔪₂) x = x₂ := by
  constructor
  · exact rayClass_pair_lifts 𝔪₁ 𝔪₂ x₁ x₂
  · rintro ⟨z,rfl,rfl⟩
    rw [transition_apply_comp,transition_apply_comp]

end Modulus

end NumberField
