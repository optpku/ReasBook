/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_66_Stabilizers
public import NumberFields_Keune_2023.Ch15.Theorem_15_66_Cofactor

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFImage
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFHasse NFExist NFReciprocity NFSplit MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

variable {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- The character value at a prime away from the given level is also the
value at the conductor, by the very definition of induction. -/
lemma prime_value {m : Modulus K} (χ : DirichletChar K m)
    (p : HeightOneSpectrum (𝓞 K)) (hp : ¬ p.asIdeal ∣ m.finitePart)
    (h : ∀ I : m.coprimeSubgroup, outside {p} I.val = 1 → χ (RayClassGroup.mk m I) = 1) :
    (primitiveCharacter χ).IsTrivialAtPrime p.asIdeal := by
  let I : m.coprimeSubgroup := ⟨_,prime_mem m p hp⟩
  have he : outside {p} I.val = 1 := by
    apply (FractionalIdeal.countEquiv K).injective
    apply Multiplicative.toAdd.injective
    ext t
    rw [FractionalIdeal.countEquiv_apply,outside_count,map_one]
    change (if t ∉ ({p} : Finset _) then
      FractionalIdeal.count K t (p.asIdeal : FractionalIdeal (𝓞 K)⁰ K) else 0) = 0
    rw [FractionalIdeal.count_maximal]
    by_cases h : p = t
    · subst t; simp
    · simp [h,Ne.symm h]
  exact ⟨⟨_,coprimeSubgroup_le (conductor_dvd χ) I.property⟩,rfl,
    (primitiveCharacter_induces χ I).symm.trans (h I he)⟩

set_option maxHeartbeats 1800000 in
/-- A subgroup contains the finite decomposition group precisely when
it contains all the shifted principal symbols at this place. -/
lemma finite_test (P : PrimePowerCofactor n p) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver p.asIdeal] (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hφ : n.IsArtinMapFor L φ) (H : Subgroup Gal(L/K)) :
    stabilizer Gal(L/K) Q ≤ H ↔
      ∀ a ∈ P.fullCofactor.oneModSubgroup, φ (p.normalizedPrincipalIdeal K a) ∈ H := by
  let F := fixedField H
  let R := Q.under (𝓞 F)
  letI : Algebra.IsIntegral (𝓞 F) (𝓞 L) := IsIntegralClosure.isIntegral_algebra _ L
  letI : R.IsMaximal := Ideal.IsMaximal.under _ _
  letI : R.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot Q R p.asIdeal
  letI := p.isMaximal
  have hn := restrict_level n F φ hφ
  have hk : (AlgEquiv.restrictNormalHom F : Gal(L/K) →* Gal(F/K)).ker = H :=
    F.restrictNormalHom_ker.trans (fixingSubgroup_fixedField H)
  have ha (a : Kˣ) (h : a ∈ P.fullCofactor.oneModSubgroup) :
      φ (p.normalizedPrincipalIdeal K a) ∈ H ↔
        full K F (outside {p} (toPrincipalIdeal (𝓞 K) K a)) = 1 := by
    rw [← remove,← hk,MonoidHom.mem_ker,
      restrict_value n F φ hφ _ (cleared P (oneModSubgroup_le_primeToSubgroup _ h))]
  rw [finite_stab]
  constructor
  · intro hs a h
    obtain ⟨hu,hf⟩ := from_one_prime p R hs
    obtain ⟨d,hd,hd'⟩ := ram_level K F
    have hm := smaller_kernel n d P.fullCofactor hn hd' (common_cofactor P d
      (fun hh => (hd.1 p).mp ((finiteExponent_pos_iff_dvd d p).mpr hh) hu))
    have h1 : full K F (toPrincipalIdeal (𝓞 K) K a) = 1 := hm ⟨a,h,rfl⟩
    apply (ha a h).mpr
    rw [remove,HeightOneSpectrum.normalizedPrincipalIdeal,map_mul,h1,map_zpow,hf,one_zpow,one_mul]
  · intro h
    let g := (full K F).comp (outside {p})
    have hg : P.fullCofactor.raySubgroup ≤ g.ker := by
      rintro _ ⟨a,h',rfl⟩
      exact (ha a h').mp (h a h')
    have he (I) (hi : I ∈ n.coprimeSubgroup) : g I = full K F I := by
      rw [show g I = full K F (outside {p} I) from rfl]
      apply congrArg
      apply outside_fixed
      intro t ht
      rw [Finset.mem_singleton.mp ht]
      exact hi p ((finiteExponent_pos_iff_dvd n p).mpr P.prime_dvd)
    obtain ⟨hm,hv⟩ := represent (cofactor_le P) hn g hg he
    apply finite_full P.fullCofactor hm p.asIdeal _ R
    intro χ hχ
    exact prime_value χ p P.not_dvd_cofactor (fun I hI =>
      hv χ hχ I (by rw [show g I = full K F (outside {p} I.val) from rfl,hI,map_one]))

set_option maxHeartbeats 1800000 in
lemma infinite_test (n : Modulus K) (v : InfinitePlace K)
    (w : InfinitePlace L) [w.1.LiesOver v.1]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (hφ : n.IsArtinMapFor L φ) (H : Subgroup Gal(L/K)) :
    stabilizer Gal(L/K) w ≤ H ↔
      ∀ a ∈ (n.removeInfinitePlace v).oneModSubgroup, φ (toPrincipalIdeal (𝓞 K) K a) ∈ H := by
  let F := fixedField H
  let m := n.removeInfinitePlace v
  let u := w.comap (algebraMap F L)
  have huv : u.comap (algebraMap K F) = v := by
    unfold u
    rw [← InfinitePlace.comap_comp,← IsScalarTower.algebraMap_eq K F L]
    exact InfinitePlace.LiesOver.comap_eq w v
  have hn := restrict_level n F φ hφ
  have hk : (AlgEquiv.restrictNormalHom F : Gal(L/K) →* Gal(F/K)).ker = H :=
    F.restrictNormalHom_ker.trans (fixingSubgroup_fixedField H)
  have ha (a : Kˣ) (h : a ∈ m.oneModSubgroup) :
      φ (toPrincipalIdeal (𝓞 K) K a) ∈ H ↔ full K F (toPrincipalIdeal (𝓞 K) K a) = 1 := by
    have hi : toPrincipalIdeal (𝓞 K) K a ∈ n.coprimeSubgroup :=
      oneModSubgroup_le_primeToSubgroup m h
    rw [← hk,MonoidHom.mem_ker,restrict_value n F φ hφ _ hi]
  rw [infinite_stab,← InfinitePlace.isUnramifiedIn_comap,huv]
  constructor
  · intro hs a h
    obtain ⟨d,hd,hd'⟩ := ram_level K F
    have hle : n ⊓ d ≤ m := by
      refine ⟨(show n ⊓ d ≤ n from inf_le_left).1,?_⟩
      intro t ht
      refine ⟨(show n ⊓ d ≤ n from inf_le_left).2 ht,?_⟩
      intro he
      have ht' : t = v := he
      subst t
      exact (hd.2 v).mp ((show n ⊓ d ≤ d from inf_le_right).2 ht) hs
    exact (ha a h).mpr (smaller_kernel n d m hn hd' hle ⟨a,h,rfl⟩)
  · intro h
    have hm : m ≤ n := ⟨dvd_refl _,fun _ ht => ht.1⟩
    have hg : m.raySubgroup ≤ (full K F).ker := by
      rintro _ ⟨a,ha',rfl⟩
      exact (ha a ha').mp (h a ha')
    have hr := (represent hm hn (full K F) hg (fun _ _ => rfl)).1
    exact infinite_full m hr v (fun h => h.2 rfl)

end NumberField.NFImage
