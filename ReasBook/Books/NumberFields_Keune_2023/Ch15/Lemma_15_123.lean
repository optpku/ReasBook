/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic.NoncommRing
public import NumberFields_Keune_2023.Ch15.Lemma_15_123_Augmentation
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.Finite.Defs
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # Lemma 15.70 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u

namespace MonoidAlgebra

variable (G : Type u) [Group G]

def deltaHom : G →* Multiplicative (augmentationCotangent G) where
  toFun σ :=
    Multiplicative.ofAdd
      (toAugmentationCotangent G
        ⟨MonoidAlgebra.of ℤ G σ - 1, of_sub_one_mem_augmentationIdeal G σ⟩)
  map_one' := by
    change toAugmentationCotangent G ⟨MonoidAlgebra.of ℤ G 1 - 1, of_sub_one_mem_augmentationIdeal G 1⟩ = 0
    apply (toAugmentationCotangent_eq_zero G _).mpr
    change MonoidAlgebra.of ℤ G 1 - 1 ∈ (augmentationIdeal G) ^ 2
    rw [map_one, sub_self]
    exact ((augmentationIdeal G) ^ 2).zero_mem
  map_mul' := by
    intro g h
    let d (a : G) : augmentationIdeal G := ⟨MonoidAlgebra.of ℤ G a - 1, of_sub_one_mem_augmentationIdeal G a⟩
    change toAugmentationCotangent G (d (g * h)) = toAugmentationCotangent G (d g) + toAugmentationCotangent G (d h)
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    apply (toAugmentationCotangent_eq_zero G _).mpr
    change MonoidAlgebra.of ℤ G (g * h) - 1 - ((MonoidAlgebra.of ℤ G g - 1) + (MonoidAlgebra.of ℤ G h - 1)) ∈ (augmentationIdeal G) ^ 2
    have e : MonoidAlgebra.of ℤ G (g * h) - 1 - ((MonoidAlgebra.of ℤ G g - 1) + (MonoidAlgebra.of ℤ G h - 1)) = (MonoidAlgebra.of ℤ G g - 1) * (MonoidAlgebra.of ℤ G h - 1) := by
      rw [map_mul]
      noncomm_ring
    rw [e]
    change _ ∈ ((augmentationIdeal G : Submodule ℤ[G] ℤ[G]) ^ 2)
    rw [show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ' _ one_ne_zero, Submodule.pow_one]
    exact Ideal.mul_mem_mul (of_sub_one_mem_augmentationIdeal G g) (of_sub_one_mem_augmentationIdeal G h)

/-- The defining formula `δ σ = σ - 1 mod I(G)²` of `deltaHom`. -/
@[simp]
theorem deltaHom_apply (σ : G) :
    deltaHom G σ
      = Multiplicative.ofAdd
        (toAugmentationCotangent G
          ⟨MonoidAlgebra.of ℤ G σ - 1, of_sub_one_mem_augmentationIdeal G σ⟩) := by
  rfl

def deltaStarHom : Additive (Abelianization G) →+ augmentationCotangent G :=
  MonoidHom.toAdditive (Abelianization.lift (deltaHom G))

/-- The induced homomorphism `δ_*` sends the class of `σ : G` to `σ - 1 mod I(G)²`. -/
@[simp]
theorem deltaStarHom_apply (σ : G) :
    deltaStarHom G (Additive.ofMul (Abelianization.of σ))
      = toAugmentationCotangent G
        ⟨MonoidAlgebra.of ℤ G σ - 1, of_sub_one_mem_augmentationIdeal G σ⟩ := by
  change Multiplicative.toAdd (Abelianization.lift (deltaHom G) (Abelianization.of σ)) = _
  rw [Abelianization.lift_apply_of]
  rfl

/-- The induced homomorphism `δ_* : G ⧸ G' → I(G) ⧸ I(G)²` is bijective for a finite group
`G`. -/
theorem augmentationCotangentEquiv_bijective [Finite G] :
    Function.Bijective (deltaStarHom G) := by
  constructor
  · let f : G → Additive (Abelianization G) := fun g => Additive.ofMul (Abelianization.of g)
    let ψ : ℤ[G] →+ Additive (Abelianization G) :=
      { toFun := fun x => x.coeff.sum fun g n => n • f g
        map_zero' := by
          change (0 : G →₀ ℤ).sum (fun g n => n • f g) = 0
          simp
        map_add' := by
          intro x y
          change (x.coeff + y.coeff).sum (fun g n => n • f g) = x.coeff.sum (fun g n => n • f g) + y.coeff.sum (fun g n => n • f g)
          apply Finsupp.sum_add_index' <;> intros <;> simp [add_smul] }
    have hψ : ∀ g : G, ψ (MonoidAlgebra.of ℤ G g) = f g := by
      intro g
      change (Finsupp.single g (1 : ℤ)).sum (fun a n => n • f a) = f g
      rw [Finsupp.sum_single_index (by simp), one_smul]
    have hψ1 : ψ 1 = 0 := by
      rw [← map_one (MonoidAlgebra.of ℤ G), hψ]
      exact congrArg Additive.ofMul (map_one (Abelianization.of : G →* Abelianization G))
    have hp : ∀ x y : ℤ[G], ψ (x * y) = augmentation G x • ψ y + augmentation G y • ψ x := by
      intro x
      induction x using MonoidAlgebra.induction_on with
      | hM g =>
        intro y
        induction y using MonoidAlgebra.induction_on with
        | hM h =>
          rw [← map_mul, hψ, hψ, hψ, augmentation_of, augmentation_of, one_smul, one_smul, add_comm]
          exact congrArg Additive.ofMul (map_mul (Abelianization.of : G →* Abelianization G) g h)
        | hadd a b ha hb =>
          rw [mul_add, map_add, ha, hb, map_add, map_add, smul_add, add_smul]
          exact add_add_add_comm _ _ _ _
        | hsmul r a ha =>
          rw [mul_smul_comm, map_zsmul, ha, smul_add, map_zsmul, map_zsmul, smul_assoc, smul_comm r (augmentation G (MonoidAlgebra.of ℤ G g))]
      | hadd a b ha hb =>
        intro y
        rw [add_mul, map_add, ha, hb, map_add, map_add, add_smul, smul_add]
        exact add_add_add_comm _ _ _ _
      | hsmul r a ha =>
        intro y
        rw [smul_mul_assoc, map_zsmul, ha, smul_add, map_zsmul, map_zsmul, smul_assoc, smul_comm r (augmentation G y)]
    have hk : ∀ x : ℤ[G], x ∈ (augmentationIdeal G) ^ 2 → ψ x = 0 := by
      intro x hx
      change x ∈ ((augmentationIdeal G : Submodule ℤ[G] ℤ[G]) ^ 2) at hx
      rw [show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ' _ one_ne_zero, Submodule.pow_one] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        change augmentation G a = 0 at ha
        change augmentation G b = 0 at hb
        rw [hp, ha, hb, zero_smul, zero_smul, add_zero]
      · intro a b ha hb
        rw [map_add, ha, hb, add_zero]
    have hinj0 : ∀ z : Additive (Abelianization G), deltaStarHom G z = 0 → z = 0 := by
      intro z hz
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
      change Abelianization.of g = Additive.toMul z at hg
      have he : f g = z := congrArg Additive.ofMul hg
      rw [← he] at hz ⊢
      change deltaStarHom G (Additive.ofMul (Abelianization.of g)) = 0 at hz
      rw [deltaStarHom_apply] at hz
      have hm : MonoidAlgebra.of ℤ G g - 1 ∈ (augmentationIdeal G) ^ 2 := (toAugmentationCotangent_eq_zero G _).mp hz
      have h := hk _ hm
      rwa [map_sub, hψ, hψ1, sub_zero] at h
    intro x y hxy
    apply sub_eq_zero.mp
    apply hinj0
    rw [map_sub, hxy, sub_self]
  · have hs : ∀ x : ℤ[G], ∃ a : Additive (Abelianization G), ∃ y : augmentationIdeal G, (y : ℤ[G]) = x - augmentation G x • (1 : ℤ[G]) ∧ deltaStarHom G a = toAugmentationCotangent G y := by
      intro x
      induction x using MonoidAlgebra.induction_on with
      | hM g =>
        refine ⟨Additive.ofMul (Abelianization.of g), ⟨MonoidAlgebra.of ℤ G g - 1, of_sub_one_mem_augmentationIdeal G g⟩, ?_, deltaStarHom_apply G g⟩
        rw [augmentation_of, one_smul]
      | hadd a b ha hb =>
        obtain ⟨s, u, hu, hs⟩ := ha
        obtain ⟨t, v, hv, ht⟩ := hb
        refine ⟨s + t, u + v, ?_, ?_⟩
        · change (u : ℤ[G]) + (v : ℤ[G]) = _
          rw [hu, hv, map_add, add_smul, add_sub_add_comm]
        · rw [map_add, map_add, hs, ht]
      | hsmul r a ha =>
        obtain ⟨s, u, hu, hs⟩ := ha
        refine ⟨r • s, r • u, ?_, ?_⟩
        · change r • (u : ℤ[G]) = _
          rw [hu, map_zsmul, smul_assoc, smul_sub]
        · rw [map_zsmul, map_zsmul, hs]
    intro z
    obtain ⟨x, rfl⟩ := toAugmentationCotangent_surjective G z
    obtain ⟨a, y, hy, ha⟩ := hs (x : ℤ[G])
    have hx : augmentation G (x : ℤ[G]) = 0 := x.property
    rw [hx, zero_smul, sub_zero] at hy
    exact ⟨a, ha.trans (congrArg (toAugmentationCotangent G) (Subtype.ext hy))⟩

def augmentationCotangentEquiv [Finite G] :
    Additive (Abelianization G) ≃+ augmentationCotangent G :=
  AddEquiv.ofBijective (deltaStarHom G) (augmentationCotangentEquiv_bijective G)

/-- The isomorphism `δ_*` sends the class `σ̄` of `σ : G` to `σ - 1` modulo `I(G)²`. -/
@[simp]
theorem augmentationCotangentEquiv_apply [Finite G] (σ : G) :
    augmentationCotangentEquiv G (Additive.ofMul (Abelianization.of σ))
      = toAugmentationCotangent G
        ⟨MonoidAlgebra.of ℤ G σ - 1, of_sub_one_mem_augmentationIdeal G σ⟩ := by
  exact deltaStarHom_apply G σ

end MonoidAlgebra
