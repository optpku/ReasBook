/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_RayCharacterBase
public import NumberFields_Keune_2023.Ch13.Proposition_13_41
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

@[expose] public section

open scoped NumberField nonZeroDivisors
open CategoryTheory

noncomputable section

universe u

namespace NumberField
variable {K : Type u} [Field K]
namespace Modulus
section NumberField
variable [NumberField K]

def Induces {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (χ : DirichletChar K 𝔪)
    (ψ : DirichletChar K 𝔫) : Prop :=
  ∀ I : 𝔫.coprimeSubgroup,
    ψ (RayClassGroup.mk 𝔫 I) =
      χ (RayClassGroup.mk 𝔪 ⟨(I : (FractionalIdeal (𝓞 K)⁰ K)ˣ), coprimeSubgroup_le h I.2⟩)

theorem Induces.refl (𝔪 : Modulus K) (χ : DirichletChar K 𝔪) :
    Induces (dvd_refl 𝔪) χ χ := by intro I; rfl

theorem Induces.trans {𝔪 𝔫 𝔩 : Modulus K} {h₁ : 𝔪 ∣ 𝔫} {h₂ : 𝔫 ∣ 𝔩}
    {χ : DirichletChar K 𝔪} {ψ : DirichletChar K 𝔫} {ρ : DirichletChar K 𝔩}
    (hi₁ : Induces h₁ χ ψ) (hi₂ : Induces h₂ ψ ρ) :
    Induces (dvd_trans h₁ h₂) χ ρ := by
  intro I
  rw [hi₂ I]
  exact hi₁ ⟨I.val, coprimeSubgroup_le h₂ I.2⟩

def IsPrimitive {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) : Prop :=
  ∀ 𝔪 (h : 𝔪 ∣ 𝔫), 𝔪 ≠ 𝔫 → ¬ ∃ χ₀ : DirichletChar K 𝔪, Induces h χ₀ χ

theorem isPrimitive_iff {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) :
    IsPrimitive χ ↔ ∀ 𝔪 (h : 𝔪 ∣ 𝔫), 𝔪 ≠ 𝔫 → ¬ ∃ χ₀ : DirichletChar K 𝔪, Induces h χ₀ χ :=
  Iff.rfl

private def levelWeight (m : Modulus K) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors m.finitePart).card + m.infinitePart.ncard

private theorem levelWeight_lt {m n : Modulus K} (h : m ∣ n) (hne : m ≠ n) :
    levelWeight m < levelWeight n := by
  classical
  have hf := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    m.finitePart_ne_bot n.finitePart_ne_bot).1 h.1
  have hfc := Multiset.card_le_card hf
  have hi := Set.ncard_le_ncard h.2
  unfold levelWeight
  by_contra! hnot
  have hef := Multiset.eq_of_le_of_card_le hf (by omega)
  have hei := Set.eq_of_subset_of_ncard_le h.2 (by omega)
  have he := (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors
    m.finitePart_ne_bot n.finitePart_ne_bot).2 hef
  exact hne (modulus_ext (associated_iff_eq.1 he) hei)

theorem exists_isPrimitive_induces {𝔫 : Modulus K} (χ : DirichletChar K 𝔫) :
    ∃ 𝔠 : Modulus K, ∃ h : 𝔠 ∣ 𝔫, ∃ χ₀ : DirichletChar K 𝔠,
      IsPrimitive χ₀ ∧ Induces h χ₀ χ := by
  classical
  have hE : ∃ k : ℕ, ∃ m : Modulus K, ∃ h : m ∣ 𝔫, ∃ ψ : DirichletChar K m,
      Induces h ψ χ ∧ levelWeight m = k :=
    ⟨levelWeight 𝔫,𝔫,dvd_refl _,χ,Induces.refl _ _,rfl⟩
  obtain ⟨m,h,ψ,hψ,hw⟩ := Nat.find_spec hE
  refine ⟨m,h,ψ,?_,hψ⟩
  intro c hc hne
  rintro ⟨φ,hφ⟩
  have hlt := levelWeight_lt hc hne
  have hmin : Nat.find hE ≤ levelWeight c := Nat.find_min' hE
    ⟨c,dvd_trans hc h,φ,hφ.trans hψ,rfl⟩
  omega

theorem induces_iff_comp_transition {m n : Modulus K} (h : m ∣ n)
    (χ : DirichletChar K m) (ψ : DirichletChar K n) :
    Induces h χ ψ ↔ ψ = χ.comp (RayClassGroup.transition ((le_iff_dvd _ _).2 h)) := by
  constructor
  · intro hi
    apply DirichletChar.ext
    intro I
    rw [MonoidHom.comp_apply, RayClassGroup.transition_mk]
    exact hi I
  · rintro rfl I
    rw [MonoidHom.comp_apply, RayClassGroup.transition_mk]

private theorem same_level_induces_eq {m n : Modulus K} (h : m ∣ n)
    {χ₁ χ₂ : DirichletChar K m} {ψ : DirichletChar K n}
    (h₁ : Induces h χ₁ ψ) (h₂ : Induces h χ₂ ψ) : χ₁ = χ₂ := by
  apply MonoidHom.ext
  intro a
  obtain ⟨b,rfl⟩ := RayClassGroup.transition_surjective_of_dvd h a
  have h₁' := DFunLike.congr_fun ((induces_iff_comp_transition h _ _).1 h₁) b
  have h₂' := DFunLike.congr_fun ((induces_iff_comp_transition h _ _).1 h₂) b
  exact h₁'.symm.trans h₂'

private theorem induces_inf {m n t : Modulus K} {χ : DirichletChar K t}
    (hm : m ∣ t) (hn : n ∣ t) {ψ : DirichletChar K m} {φ : DirichletChar K n}
    (hψ : Induces hm ψ χ) (hφ : Induces hn φ χ) :
    ∃ θ : DirichletChar K (m ⊓ n),
      Induces ((le_iff_dvd _ _).1 inf_le_left) θ ψ ∧
      Induces ((le_iff_dvd _ _).1 inf_le_right) θ φ := by
  have hs : m ⊔ n ≤ t := sup_le ((le_iff_dvd _ _).2 hm) ((le_iff_dvd _ _).2 hn)
  have hc : ψ.comp (RayClassGroup.transition (le_sup_left : m ≤ m⊔n)) =
      φ.comp (RayClassGroup.transition (le_sup_right : n ≤ m⊔n)) := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := RayClassGroup.transition_surjective hs x
    change ψ (RayClassGroup.transition le_sup_left (RayClassGroup.transition hs a)) =
      φ (RayClassGroup.transition le_sup_right (RayClassGroup.transition hs a))
    have h₁ := DFunLike.congr_fun (RayClassGroup.transition_comp (le_sup_left : m ≤ m⊔n) hs) a
    have h₂ := DFunLike.congr_fun (RayClassGroup.transition_comp (le_sup_right : n ≤ m⊔n) hs) a
    change RayClassGroup.transition le_sup_left (RayClassGroup.transition hs a) = _ at h₁
    change RayClassGroup.transition le_sup_right (RayClassGroup.transition hs a) = _ at h₂
    rw [h₁,h₂]
    exact (DFunLike.congr_fun ((induces_iff_comp_transition hm _ _).1 hψ) a).symm.trans
      (DFunLike.congr_fun ((induces_iff_comp_transition hn _ _).1 hφ) a)
  let up : ℂˣ →* ULift.{u} ℂˣ := { toFun := ULift.up, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let down : ULift.{u} ℂˣ →* ℂˣ := { toFun := ULift.down, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let f : CommGrpCat.of (m.RayClassGroup) ⟶ CommGrpCat.of (ULift.{u} ℂˣ) := CommGrpCat.ofHom (up.comp ψ)
  let g : CommGrpCat.of (n.RayClassGroup) ⟶ CommGrpCat.of (ULift.{u} ℂˣ) := CommGrpCat.ofHom (up.comp φ)
  have hfg : rayClassGroupProjection le_sup_left ≫ f = rayClassGroupProjection le_sup_right ≫ g := by
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact congrArg ULift.up (DFunLike.congr_fun hc x)
  obtain ⟨θ,hθm,hθn⟩ := (rayClassGroup_isPushout_of_inf_sup m n).exists_desc f g hfg
  refine ⟨down.comp θ.hom, ?_, ?_⟩
  · apply (induces_iff_comp_transition _ _ _).2
    apply MonoidHom.ext
    intro x
    exact (congrArg ULift.down (DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom hθm) x)).symm
  · apply (induces_iff_comp_transition _ _ _).2
    apply MonoidHom.ext
    intro x
    exact (congrArg ULift.down (DFunLike.congr_fun (congrArg CommGrpCat.Hom.hom hθn) x)).symm

theorem eq_of_isPrimitive_induces {𝔫 : Modulus K} {χ : DirichletChar K 𝔫} {𝔪 𝔪' : Modulus K}
    (h : 𝔪 ∣ 𝔫) (h' : 𝔪' ∣ 𝔫) {χ₀ : DirichletChar K 𝔪} {χ₀' : DirichletChar K 𝔪'}
    (hp : IsPrimitive χ₀) (hp' : IsPrimitive χ₀') (hi : Induces h χ₀ χ) (hi' : Induces h' χ₀' χ) :
    𝔪 = 𝔪' := by
  obtain ⟨θ,hθm,hθn⟩ := induces_inf h h' hi hi'
  have h₁ : 𝔪 ⊓ 𝔪' = 𝔪 := by
    by_contra he
    exact hp (𝔪 ⊓ 𝔪') ((le_iff_dvd _ _).1 inf_le_left) he ⟨θ,hθm⟩
  have h₂ : 𝔪 ⊓ 𝔪' = 𝔪' := by
    by_contra he
    exact hp' (𝔪 ⊓ 𝔪') ((le_iff_dvd _ _).1 inf_le_right) he ⟨θ,hθn⟩
  exact h₁.symm.trans h₂

end NumberField

end Modulus

end NumberField
