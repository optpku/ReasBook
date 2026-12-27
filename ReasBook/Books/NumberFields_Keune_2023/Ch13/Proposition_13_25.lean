/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_25_ProjectiveSystem
public import NumberFields_Keune_2023.Ch13.Proposition_13_19
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Proposition 13.10 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Modulus

open CategoryTheory CategoryTheory.Limits
open scoped NumberField nonZeroDivisors

variable {K : Type u} [Field K] [NumberField K]

private def finiteResidueMap {m n : Modulus K} (h : m ≤ n) :
    n.finiteResidueUnits →* m.finiteResidueUnits :=
  Units.map (Ideal.Quotient.factor (Ideal.le_of_dvd h.1)).toMonoidHom

private theorem finiteResidueMap_primeTo {m n : Modulus K} (h : m ≤ n)
    (α : n.primeToSubgroup) :
    finiteResidueMap h (primeToResidueUnits n α) =
      primeToResidueUnits m ⟨α.1, primeToSubgroup_antitone h α.2⟩ := by
  obtain ⟨a,b,hab,hb⟩ := exists_integralNumerator n α
  have hb' : Ideal.Quotient.mk m.finitePart b = 1 := by
    rw [← Ideal.Quotient.factor_mk (Ideal.le_of_dvd h.1), hb, map_one]
  apply Units.ext
  change Ideal.Quotient.factor (Ideal.le_of_dvd h.1) (primeToResidueUnits n α : 𝓞 K ⧸ n.finitePart) =
    (primeToResidueUnits m ⟨α.1, primeToSubgroup_antitone h α.2⟩ : 𝓞 K ⧸ m.finitePart)
  rw [primeToResidueUnits_apply n α a b hab hb, Ideal.Quotient.factor_mk,
    primeToResidueUnits_apply m ⟨α.1, primeToSubgroup_antitone h α.2⟩ a b hab hb']

private theorem finiteResidueMap_natural
    (e : ∀ m : Modulus K, m.residueClassGroup ≃* (m.finiteResidueUnits × m.realSignGroup))
    (he : ∀ m, (e m).toMonoidHom = residueClassGroupHomToFiniteResidueUnitsProdRealSigns m)
    {m n : Modulus K} (h : m ≤ n) (x : n.residueClassGroup) :
      (e m (residueClassMapOfLe h x)).1 = finiteResidueMap h (e n x).1 := by
  obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective
    (n.oneModSubgroup.subgroupOf n.primeToSubgroup) x
  rw [show QuotientGroup.mk' (n.oneModSubgroup.subgroupOf n.primeToSubgroup) α = residueClassGroup.mk n α from rfl, residueClassMapOfLe_mk, residueClassGroupEquivFiniteResidueUnitsProdRealSigns_apply m (e m) (he m),
    residueClassGroupEquivFiniteResidueUnitsProdRealSigns_apply n (e n) (he n)]
  exact (finiteResidueMap_primeTo h α).symm

private theorem signs_natural
    (e : ∀ m : Modulus K, m.residueClassGroup ≃* (m.finiteResidueUnits × m.realSignGroup))
    (he : ∀ m, (e m).toMonoidHom = residueClassGroupHomToFiniteResidueUnitsProdRealSigns m)
    {m n : Modulus K} (h : m ≤ n) (x : n.residueClassGroup) (w : m.realPlaces) :
      (e m (residueClassMapOfLe h x)).2 w = (e n x).2 ⟨w.1, h.2 w.2.1, w.2.2⟩ := by
  obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective
    (n.oneModSubgroup.subgroupOf n.primeToSubgroup) x
  rw [show QuotientGroup.mk' (n.oneModSubgroup.subgroupOf n.primeToSubgroup) α = residueClassGroup.mk n α from rfl, residueClassMapOfLe_mk, residueClassGroupEquivFiniteResidueUnitsProdRealSigns_apply m (e m) (he m),
    residueClassGroupEquivFiniteResidueUnitsProdRealSigns_apply n (e n) (he n)]
  rfl

private theorem comparison_bijective (m n : Modulus K) (h : Disjoint m n) :
    Function.Bijective
      (fun x : (m*n).residueClassGroup ↦
        (residueClassMapOfLe (le_mul_right m n) x, residueClassMapOfLe (le_mul_left m n) x)) := by
  classical
  have hmn : m ⊓ n = 1 := (disjoint_iff_gcd_eq_one m n).mp h
  have hc : IsCoprime m.finitePart n.finitePart :=
    Ideal.isCoprime_iff_sup_eq.mpr (congrArg finitePart hmn)
  have hi : m.infinitePart ∩ n.infinitePart = ∅ := congrArg infinitePart hmn
  choose e he using fun m : Modulus K ↦ residueClassGroupEquivFiniteResidueUnitsProdRealSigns m
  let r : (𝓞 K ⧸ (m*n).finitePart) ≃+* (𝓞 K ⧸ m.finitePart) × (𝓞 K ⧸ n.finitePart) :=
    Ideal.quotientMulEquivQuotientProd _ _ hc
  have hr₁ (u : (m*n).finiteResidueUnits) :
      (r (u : 𝓞 K ⧸ (m*n).finitePart)).1 = (finiteResidueMap (le_mul_right m n) u : 𝓞 K ⧸ m.finitePart) :=
    Ideal.quotientMulEquivQuotientProd_fst _ _ hc _
  have hr₂ (u : (m*n).finiteResidueUnits) :
      (r (u : 𝓞 K ⧸ (m*n).finitePart)).2 = (finiteResidueMap (le_mul_left m n) u : 𝓞 K ⧸ n.finitePart) :=
    Ideal.quotientMulEquivQuotientProd_snd _ _ hc _
  constructor
  · intro x y hxy
    have hx₁ := congrArg Prod.fst hxy
    have hx₂ := congrArg Prod.snd hxy
    change residueClassMapOfLe (le_mul_right m n) x = residueClassMapOfLe (le_mul_right m n) y at hx₁
    change residueClassMapOfLe (le_mul_left m n) x = residueClassMapOfLe (le_mul_left m n) y at hx₂
    apply (e (m*n)).injective
    refine Prod.ext ?_ ?_
    · apply Units.ext
      apply r.injective
      refine Prod.ext ?_ ?_
      · rw [hr₁, hr₁, ← finiteResidueMap_natural e he, ← finiteResidueMap_natural e he, hx₁]
      · rw [hr₂, hr₂, ← finiteResidueMap_natural e he, ← finiteResidueMap_natural e he, hx₂]
    · funext w
      rcases w.2.1 with hm | hn
      · have h' := congrArg (fun a : m.residueClassGroup ↦ (e m a).2 ⟨w.1, hm, w.2.2⟩) hx₁
        simpa only [signs_natural e he] using h'
      · have h' := congrArg (fun a : n.residueClassGroup ↦ (e n a).2 ⟨w.1, hn, w.2.2⟩) hx₂
        simpa only [signs_natural e he] using h'
  · rintro ⟨x,y⟩
    let w : ((𝓞 K ⧸ m.finitePart) × (𝓞 K ⧸ n.finitePart))ˣ :=
      ⟨((e m x).1.val, (e n y).1.val),
        ((e m x).1.inv, (e n y).1.inv), by ext <;> simp, by ext <;> simp⟩
    let u : (m*n).finiteResidueUnits := (Units.mapEquiv r.toMulEquiv).symm w
    have hu : r (u : 𝓞 K ⧸ (m*n).finitePart) = w.val := by
      change ((Units.mapEquiv r.toMulEquiv) u).val = _
      rw [show (Units.mapEquiv r.toMulEquiv) u = w from MulEquiv.apply_symm_apply _ _]
    let s : (m*n).realSignGroup := fun v ↦
      if hm : v.1 ∈ m.infinitePart then (e m x).2 ⟨v.1, hm, v.2.2⟩
      else (e n y).2 ⟨v.1, v.2.1.resolve_left hm, v.2.2⟩
    let z := (e (m*n)).symm (u,s)
    have hz : e (m*n) z = (u,s) := MulEquiv.apply_symm_apply _ _
    refine ⟨z, Prod.ext ?_ ?_⟩
    · apply (e m).injective
      refine Prod.ext ?_ ?_
      · rw [finiteResidueMap_natural e he, hz]
        apply Units.ext
        exact (hr₁ u).symm.trans (congrArg Prod.fst hu)
      · funext v
        rw [signs_natural e he, hz]
        simp [s, v.2.1]
    · apply (e n).injective
      refine Prod.ext ?_ ?_
      · rw [finiteResidueMap_natural e he, hz]
        apply Units.ext
        exact (hr₂ u).symm.trans (congrArg Prod.snd hu)
      · funext v
        rw [signs_natural e he, hz]
        have hv : v.1 ∉ m.infinitePart := by
          intro hv
          have hmem : v.1 ∈ m.infinitePart ∩ n.infinitePart := ⟨hv,v.2.1⟩
          rw [hi] at hmem
          exact hmem
        simp [s,hv]

theorem isMultiplicative_projectiveResidueClassGroup (K : Type u) [Field K] [NumberField K] :
    ArithmeticProjectiveSystem.IsMultiplicative (projectiveResidueClassGroup K) := by
  intro m n h
  let F := projectiveResidueClassGroup K
  let f : F.component (m*n) ⟶ AddCommGrpCat.of (F.component m × F.component n) :=
    AddCommGrpCat.ofHom ((ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n)).hom.prod
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)).hom)
  let b := AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)
  have hF : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 (comparison_bijective m n h)
  change IsIso (biprod.lift (ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n))
    (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)))
  have he : f ≫ b.inv = biprod.lift
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_right m n))
      (ArithmeticProjectiveSystem.mapDvd F (le_mul_left m n)) := by
    apply biprod.hom_ext
    · change f ≫ (AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)).inv ≫ biprod.fst = _
      rw [AddCommGrpCat.biprodIsoProd_inv_comp_fst, biprod.lift_fst]
      rfl
    · change f ≫ (AddCommGrpCat.biprodIsoProd (F.component m) (F.component n)).inv ≫ biprod.snd = _
      rw [AddCommGrpCat.biprodIsoProd_inv_comp_snd, biprod.lift_snd]
      rfl
  rw [← he]
  infer_instance

end Modulus

end NumberField
