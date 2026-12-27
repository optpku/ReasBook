/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.FieldTheory.Galois.Basic
public import NumberFields_Keune_2023.Ch18.Corollary_18_124_ArtinLFunction
public import NumberFields_Keune_2023.Ch18.Proposition_18_111_LFunction

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L] [IsGalois K L]

set_option backward.isDefEq.respectTransparency false

namespace ArtinLFunction
section
variable {G G' : Type*} [Group G] [Group G'] [Fintype G] [Fintype G']

open scoped Classical in
lemma sum_lift (f : G →* G') (hf : Function.Surjective f) (a : G' → ℂ) :
    ∑ x, a (f x) = (Fintype.card f.ker : ℂ) * ∑ y, a y := by
  rw [← Fintype.sum_fiberwise f,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨g,rfl⟩ := hf y
  let e : f.ker ≃ {x // f x = f g} := {
    toFun := fun x => ⟨x.1*g,by rw [map_mul,MonoidHom.mem_ker.mp x.2,one_mul]⟩
    invFun := fun x => ⟨x.1*g⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,x.2,mul_inv_cancel])⟩
    left_inv := fun x => Subtype.ext (mul_inv_cancel_right _ _)
    right_inv := fun x => Subtype.ext (inv_mul_cancel_right _ _) }
  simp_rw [show ∀ x : {x // f x = f g}, f x.1 = f g from fun x => x.2]
  rw [Finset.sum_const,Finset.card_univ,← Fintype.card_congr e,nsmul_eq_mul]

open scoped Classical in
lemma card_preimage (f : G →* G') (hf : Function.Surjective f) (H : Subgroup G') :
    (Fintype.card (H.comap f) : ℂ) = (Fintype.card f.ker : ℂ) * Fintype.card H := by
  have h := sum_lift f hf (fun y => if y ∈ H then 1 else 0)
  have he : ∀ x : G, f x ∈ H ↔ x ∈ H.comap f := fun _ => Iff.rfl
  simp_rw [he] at h
  rw [Finset.sum_boole,Finset.sum_boole,← Finset.card_subtype,← Finset.card_subtype,
    Finset.subtype_univ,Finset.subtype_univ,Finset.card_univ,Finset.card_univ] at h
  exact h

open scoped Classical in
lemma induction_lift (f : G →* G') (hf : Function.Surjective f) (H : Subgroup G')
    (χ : H → ℂ) :
    Representation.inducedCharacter (H.comap f) (fun σ => χ ⟨f σ.1,σ.2⟩) =
      (Representation.inducedCharacter H χ) ∘ f := by
  funext g
  let b (y : G') := if h : y ∈ H then χ ⟨y,h⟩ else 0
  have h (x : G) :
      (if h : x ∈ H.comap f then χ ⟨f x,h⟩ else 0) = b (f x) := by
    by_cases hx : x ∈ H.comap f
    · unfold b; rw [dif_pos hx,dif_pos (show f x ∈ H from hx)]
    · unfold b; rw [dif_neg hx,dif_neg (show f x ∉ H from hx)]
  unfold Representation.inducedCharacter
  simp only [Function.comp_apply,h,card_preimage f hf]
  simp only [map_mul,map_inv]
  rw [sum_lift f hf (fun y => b (y⁻¹ * f g * y))]
  have h0 : (Fintype.card f.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change _ = _ * ∑ y : G', b (y⁻¹ * f g * y)
  field_simp
end

structure PulledValues (K M : Type u) [Field K] [Field M] [Algebra K M]
    [NumberField K] [NumberField M] [FiniteDimensional K M] [IsGalois K M] where
  toFun : (H : Subgroup Gal(M/K)) → ℂ → (H → ℂ) → ℂ
  induction_property : ∀ (H : Subgroup Gal(M/K)) (χ : H → ℂ) (s : ℂ),
    toFun ⊤ s (Representation.topCharacter (Representation.inducedCharacter H χ)) = toFun H s χ
  trivialCharacter_top_eq_dedekindZeta : ∀ s : ℂ, toFun ⊤ s (fun _ ↦ 1) = dedekindZeta K s

def restrict (A : ArtinLFunction K L) (M : IntermediateField K L) [IsGalois K M] :
    PulledValues K M where
  toFun H s χ :=
    A.toFun (H.comap (AlgEquiv.restrictNormalHom M)) s
      (fun σ ↦ χ ⟨AlgEquiv.restrictNormalHom M σ.1, σ.2⟩)
  induction_property H χ s := by
    have he := A.induction_property (H.comap (AlgEquiv.restrictNormalHom M))
      (fun σ => χ ⟨AlgEquiv.restrictNormalHom M σ.1,σ.2⟩) s
    rw [induction_lift _ (AlgEquiv.restrictNormalHom_surjective L)] at he
    exact he
  trivialCharacter_top_eq_dedekindZeta := A.trivialCharacter_top_eq_dedekindZeta

def restrictTheory (A : ArtinLFunction K L) (M : IntermediateField K L) [IsGalois K M]
    (hM : ∀ s : ℂ, A.toFun ((⊥ : Subgroup Gal(M/K)).comap (AlgEquiv.restrictNormalHom M))
      s (fun _ => 1) = dedekindZeta M s) : ArtinLFunction K M where
  toFun := (A.restrict M).toFun
  induction_property := (A.restrict M).induction_property
  trivialCharacter_eq_dedekindZeta := hM
  trivialCharacter_top_eq_dedekindZeta := (A.restrict M).trivialCharacter_top_eq_dedekindZeta

theorem restrict_toFun (A : ArtinLFunction K L) (M : IntermediateField K L) [IsGalois K M]
    (H : Subgroup Gal(M/K)) (s : ℂ) (χ : H → ℂ) :
    (A.restrict M).toFun H s χ =
      A.toFun (H.comap (AlgEquiv.restrictNormalHom M)) s
        (fun σ ↦ χ ⟨AlgEquiv.restrictNormalHom M σ.1, σ.2⟩) := rfl

theorem inflation_invariant (A : ArtinLFunction K L) (M : IntermediateField K L) [IsGalois K M]
    (χ : Gal(M/K) → ℂ) (s : ℂ) :
    (A.restrict M).toFun ⊤ s (Representation.topCharacter χ) =
      A.toFun ⊤ s
        (Representation.topCharacter (fun σ ↦ χ (AlgEquiv.restrictNormalHom M σ))) := rfl

end ArtinLFunction

namespace ExtensionCharacter

def inflate {M : IntermediateField K L} (f : Gal(L/K) →* Gal(M/K))
    (χ : ExtensionCharacter K M) : ExtensionCharacter K L where
  toGalois := χ.toGalois.comp f
  toIdeal := χ.toIdeal
  map_mul := χ.map_mul
  map_one := χ.map_one
  norm_le_one := χ.norm_le_one

@[simp]
theorem toGalois_inflate {M : IntermediateField K L} (f : Gal(L/K) →* Gal(M/K))
    (χ : ExtensionCharacter K M) : (inflate f χ).toGalois = χ.toGalois.comp f := rfl

@[simp]
theorem toIdeal_inflate {M : IntermediateField K L} (f : Gal(L/K) →* Gal(M/K))
    (χ : ExtensionCharacter K M) (𝔞 : (Ideal (𝓞 K))⁰) : (inflate f χ).toIdeal 𝔞 = χ.toIdeal 𝔞 := rfl

end ExtensionCharacter

theorem artinL_inflation (φ : HeightOneSpectrum (𝓞 K) → Gal(L/K)) (M : IntermediateField K L)
    [IsGalois K M] (χ : ExtensionCharacter K M) (s : ℂ) :
    artinL φ (ExtensionCharacter.inflate (AlgEquiv.restrictNormalHom M) χ) s =
      artinL (fun P ↦ AlgEquiv.restrictNormalHom M (φ P)) χ s := rfl

end NumberField
