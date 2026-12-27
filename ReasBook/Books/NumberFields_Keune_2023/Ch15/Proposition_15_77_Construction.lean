/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77_LocalLevel

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFIndex
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFExist MulAction _root_.IntermediateField
variable [FiniteDimensional K L]

variable {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
lemma representative (P : PrimePowerCofactor n p) (a : (p.adicCompletion K)ˣ) :
    ∃ b : P.fullCofactor.oneModSubgroup, Units.map (algebraMap K (p.adicCompletion K)) b.val / a ∈
      localRayUnits p P.t := by
  letI : p.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  obtain ⟨b,hb,h,_⟩ := approximate_pair p p P.fullCofactor P.not_dvd_cofactor a P.t 1
  refine ⟨⟨b,hb⟩,?_⟩
  rw [mem_localRayUnits_iff_of_pos p P.ht,Units.val_div_eq_div_val]
  exact h.2

variable [IsAbelianGalois K L]
set_option maxHeartbeats 1800000 in
lemma make (P : PrimePowerCofactor n p)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : n.IsArtinMapFor L φ) :
    ∃ θ : (p.adicCompletion K)ˣ →* Gal(L/K), IsFiniteArtinAt p θ := by
  let U := localRayUnits p P.t
  let j := QuotientGroup.mk' U
  let f := j.comp ((Units.map (algebraMap K (p.adicCompletion K)).toMonoidHom).comp
    P.fullCofactor.oneModSubgroup.subtype)
  let g := shiftedArtin P.fullCofactor (some p) φ
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨b,hb⟩ := representative P a
    exact ⟨b,QuotientGroup.eq_iff_div_mem.mpr hb⟩
  have hk : f.ker ≤ g.ker := by
    intro a ha
    have he := join_level P a ((QuotientGroup.eq_one_iff _).mp ha)
    have h1 : φ (toPrincipalIdeal (𝓞 K) K a.val) = 1 := hφ.1.2 ⟨a.val,he,rfl⟩
    have h2 := oneModSubgroup_le_primeToSubgroup n he
    change (φ (p.normalizedPrincipalIdeal K a.val))⁻¹ = 1
    have hz (r : HeightOneSpectrum (𝓞 K)) (hr : r ∈ ({p} : Finset _)) :
        FractionalIdeal.count K r (toPrincipalIdeal (𝓞 K) K a.val) = 0 := by
      rw [Finset.mem_singleton.mp hr]
      exact h2 p (P.ht_eq ▸ P.ht)
    rw [← remove,outside_fixed {p} _ hz,h1,inv_one]
  let u := Function.surjInv hf
  have hu := Function.rightInverse_surjInv hf
  let z := f.liftOfRightInverseAux u hu g hk
  refine ⟨z.comp j,n,P,φ,hφ,?_,fun a => f.liftOfRightInverseAux_comp_apply u hu g hk a⟩
  intro b hb
  have h : j b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply,h,map_one]

lemma exists_symbol (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] (p : HeightOneSpectrum (𝓞 K)) :
    ∃ θ : (p.adicCompletion K)ˣ →* Gal(L/K), IsFiniteArtinAt p θ := by
  obtain ⟨n,⟨P⟩,hn⟩ := level L p
  exact make P _ hn

end NumberField.NFIndex
