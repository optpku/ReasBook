/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_66_RayImage
public import NumberFields_Keune_2023.Ch7.Remark_7_81

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFImage
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFHasse NFExist NFReciprocity NFSplit MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

set_option maxHeartbeats 1800000 in
lemma finite_stab (H : Subgroup Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    stabilizer Gal(L/K) Q ≤ H ↔
      stabilizer Gal((fixedField H)/K) (Q.under (𝓞 (fixedField H))) = ⊥ := by
  let E := fixedField H
  have h := Ideal.stabilizer_map_restrictNormalHom (R := 𝓞 K) Q E (𝓞 E)
    (by
      intro σ x
      apply IsFractionRing.injective (𝓞 L) L
      rw [algebraMap_galRestrict_apply]
      rfl) (by
      intro σ x
      apply IsFractionRing.injective (𝓞 E) E
      rw [algebraMap_galRestrict_apply]
      rfl) (by
      intro σ x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes σ E (x : E))
  rw [← h,Subgroup.map_eq_bot_iff,E.restrictNormalHom_ker,fixingSubgroup_fixedField]

set_option maxHeartbeats 1800000 in
lemma infinite_stab (H : Subgroup Gal(L/K)) (w : InfinitePlace L) :
    stabilizer Gal(L/K) w ≤ H ↔ (w.comap (algebraMap (fixedField H) L)).IsUnramified K := by
  let E := fixedField H
  let res : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hk : res.ker = H := E.restrictNormalHom_ker.trans (fixingSubgroup_fixedField H)
  let u := w.comap (algebraMap E L)
  have he (σ : Gal(L/K)) : (σ • w).comap (algebraMap E L) = res σ • u := by
    ext x
    change w (σ⁻¹ (algebraMap E L x)) = w (algebraMap E L ((res σ)⁻¹ x))
    rw [← map_inv]
    exact congrArg (fun y => w y) (AlgEquiv.restrictNormal_commutes σ⁻¹ E x).symm
  have hs : (stabilizer Gal(L/K) w).map res = stabilizer Gal(E/K) u := by
    ext τ
    constructor
    · rintro ⟨σ,hσ,rfl⟩
      rw [mem_stabilizer_iff,← he,mem_stabilizer_iff.mp hσ]
    · intro h
      obtain ⟨σ,rfl⟩ := (show Function.Surjective res from AlgEquiv.restrictNormalHom_surjective L) τ
      have hh : (σ • w).comap (algebraMap E L) = w.comap (algebraMap E L) :=
        (he σ).trans (mem_stabilizer_iff.mp h)
      obtain ⟨δ,hδ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq hh
      have hd : δ.restrictScalars K ∈ res.ker := by
        rw [show res.ker = E.fixingSubgroup from E.restrictNormalHom_ker]
        exact (mem_fixingSubgroup_iff _ _).mpr fun x hx => δ.commutes (⟨x,hx⟩ : E)
      refine ⟨δ.restrictScalars K * σ,mem_stabilizer_iff.mpr ?_,?_⟩
      · rw [mul_smul];exact hδ
      · rw [map_mul,MonoidHom.mem_ker.mp hd,one_mul]
  rw [InfinitePlace.isUnramified_iff_stabilizer_eq_bot,← hs,Subgroup.map_eq_bot_iff,hk]

lemma same_stab {G X : Type*} [CommGroup G] [MulAction G X] {x y : X}
    (g : G) (hg : g • x = y) : stabilizer G x = stabilizer G y := by
  subst y
  ext σ
  rw [mem_stabilizer_iff,mem_stabilizer_iff,smul_comm σ g]
  constructor
  · exact congrArg (fun y => g • y)
  · intro h
    simpa using congrArg (fun y => g⁻¹ • y) h

open ArtinAtModulus

set_option maxHeartbeats 1800000 in
lemma from_one_prime (p : HeightOneSpectrum (𝓞 K)) (R : Ideal (𝓞 L)) [R.IsMaximal]
    [R.LiesOver p.asIdeal] (hr : stabilizer Gal(L/K) R = ⊥) :
    Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal ∧ full K L (HeightOneSpectrum.primeIdealUnit K p) = 1 := by
  letI : Module.Finite (𝓞 K) (𝓞 L) := IsIntegralClosure.finite (𝓞 K) K L (𝓞 L)
  letI : FaithfulSMul (𝓞 K) (𝓞 L) := FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  letI := p.isMaximal
  letI : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ K L
  have hst (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver p.asIdeal] :
      stabilizer Gal(L/K) Q = ⊥ := by
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal R Q Gal(L/K)
    exact (same_stab g hg).symm.trans hr
  have hu : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal := by
    apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
    intro Q hQ hQp
    letI : Q.LiesOver p.asIdeal := hQp
    have hb : Q.inertia Gal(L/K) = ⊥ :=
      eq_bot_iff.mpr ((Ideal.inertia_le_stabilizer Q).trans (hst Q).le)
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q Gal(L/K),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p.asIdeal Q,hb]
    simp
  refine ⟨hu,?_⟩
  obtain ⟨q⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) p.asIdeal
  letI : Finite ((𝓞 L) ⧸ q.val) := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot q.val)
  have hf := IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) q.val
  rw [hst q.val,Subgroup.mem_bot] at hf
  exact (abelianIdealArtinMap_apply_prime (GeneralizedArtinMap.fromFrobenius K L) p hu q).trans hf

end NumberField.NFImage
