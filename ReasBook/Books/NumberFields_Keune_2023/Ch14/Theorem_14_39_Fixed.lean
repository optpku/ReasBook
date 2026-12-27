/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_Action

@[expose] public noncomputable section
universe u
open scoped NumberField Pointwise nonZeroDivisors
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal
namespace NumberField.NFHasse
open NFGlobal
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Units.mulDistribMulActionRight
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {s : Finset (HeightOneSpectrum (𝓞 K))} {t : Finset (HeightOneSpectrum (𝓞 L))}
  (ht : ∀ q, q ∈ t ↔ under (𝓞 K) q ∈ s)
  (hu : ∀ p ∉ s, Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)

set_option maxHeartbeats 1500000 in
include ht hu in
lemma base_iff (a : Kˣ) :
    Units.map (algebraMap K L).toMonoidHom a ∈ (divisor t).ker ↔ a ∈ (divisor s).ker := by
  rw [unit_criterion,unit_criterion]
  constructor
  · intro h p hp
    obtain ⟨q,hq⟩ := NFSup.above L p
    haveI hqp : q.asIdeal.LiesOver p.asIdeal := ⟨congrArg asIdeal hq.symm⟩
    have e := h q (by rw [ht,hq];exact hp)
    have eq := ord_base q a
    rw [hq,(hu p hp).ramificationIdx_eq_one hqp,pow_one] at eq
    exact eq.symm.trans e
  · intro h q hq
    have eq := ord_base q a
    rw [h _ (mt (ht q).mpr hq),one_pow] at eq
    exact eq

include ht hu in
lemma norm_maps :
    ((divisor t).ker.map (Units.map (Algebra.norm K : L →* K))) ≤ (divisor s).ker := by
  rintro _ ⟨b,hb,rfl⟩
  apply (base_iff ht hu _).mp
  have h := rotation_sum ht (Additive.ofMul ⟨b,hb⟩)
  exact h ▸ ((∑ g : Gal(L/K),rotation ht g) (Additive.ofMul ⟨b,hb⟩)).toMul.property

set_option maxHeartbeats 1500000 in
include hu in
lemma fixed_index (σ : Gal(L/K)) (hσ : ∀ g : Gal(L/K),g ∈ Subgroup.zpowers σ) :
    size (∑ g,rotation ht g) (rotation ht σ - AddMonoidHom.id _) =
      ((divisor t).ker.map (Units.map (Algebra.norm K : L →* K))).relIndex (divisor s).ker := by
  let j := (divisor t).ker.subtype.toAdditive
  let f := (Units.map (algebraMap K L).toMonoidHom).toAdditive
  let T := (divisor t).ker.map (Units.map (Algebra.norm K : L →* K))
  let D := rotation ht σ - AddMonoidHom.id _
  let N := ∑ g, rotation ht g
  have hj : Function.Injective j := fun _ _ h => Additive.toMul.injective (Subtype.ext
    (congrArg Additive.toMul h))
  have hf : Function.Injective f := fun _ _ h => Additive.toMul.injective (Units.ext
    ((algebraMap K L).injective (congrArg (fun x : Additive Lˣ => (x.toMul : L)) h)))
  have hn : N.range.map j = (Subgroup.toAddSubgroup T).map f := by
    ext x
    constructor
    · rintro ⟨_,⟨b,rfl⟩,rfl⟩
      exact ⟨Additive.ofMul (Units.map (Algebra.norm K : L →* K) b.toMul.val),
        ⟨_,b.toMul.property,rfl⟩,Additive.toMul.injective (rotation_sum ht b).symm⟩
    · rintro ⟨y,hy,rfl⟩
      change y.toMul ∈ T at hy
      obtain ⟨b,hb,he⟩ := hy
      let z : Additive (divisor t).ker := Additive.ofMul ⟨b,hb⟩
      refine ⟨_,⟨z,rfl⟩,Additive.toMul.injective ?_⟩
      exact (rotation_sum ht z).trans (congrArg (Units.map (algebraMap K L).toMonoidHom) he)
  have hd : D.ker.map j = (Subgroup.toAddSubgroup (divisor s).ker).map f := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      have he := sub_eq_zero.mp (show rotation ht σ a - a = 0 from ha)
      have hs : σ • (a.toMul.val : L) = (a.toMul.val : L) :=
        congrArg (fun x : Additive (divisor t).ker => (x.toMul.val:L)) he
      have hg (g : Gal(L/K)) : g • (a.toMul.val:L) = (a.toMul.val:L) :=
        smul_eq_self_of_mem_zpowers (hσ g) hs
      obtain ⟨b,hb⟩ := IsGaloisGroup.isInvariant.isInvariant (A := K) (a.toMul.val:L) hg
      let c := Units.mk0 b (fun hz => a.toMul.val.ne_zero (hb.symm.trans (by rw [hz,map_zero])))
      have hc : Units.map (algebraMap K L).toMonoidHom c = a.toMul.val := Units.ext hb
      exact ⟨Additive.ofMul c,(base_iff ht hu c).mp (hc.symm ▸ a.toMul.property),Additive.toMul.injective hc⟩
    · rintro ⟨b,hb,rfl⟩
      let z : Additive (divisor t).ker := Additive.ofMul
        ⟨Units.map (algebraMap K L).toMonoidHom b.toMul,(base_iff ht hu b.toMul).mpr hb⟩
      exact ⟨z,sub_eq_zero.mpr (show rotation ht σ z = z from
        Additive.toMul.injective (Subtype.ext (Units.ext (σ.commutes (b.toMul:K))))),rfl⟩
  change N.range.relIndex D.ker = _
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ hj,hn,hd,
    AddSubgroup.relIndex_map_map_of_injective _ _ hf]
  rfl
end NumberField.NFHasse
