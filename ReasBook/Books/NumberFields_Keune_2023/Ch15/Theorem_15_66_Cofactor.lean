/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_66_RayImage
public import NumberFields_Keune_2023.Ch15.Remark_15_63

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFImage
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFHasse NFExist NFReciprocity NFSplit MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

open FractionalIdeal
variable {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma remove (p : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    outside {p} (toPrincipalIdeal (𝓞 K) K a) = p.normalizedPrincipalIdeal K a := by
  apply (countEquiv K).injective
  apply Multiplicative.toAdd.injective
  ext q
  rw [countEquiv_apply,countEquiv_apply,outside_count,HeightOneSpectrum.normalizedPrincipalIdeal,
    HeightOneSpectrum.adicValuation_coe,valuation_toPrincipalIdeal,WithZero.log_exp,neg_neg,
    Units.val_mul,count_mul K q (Units.ne_zero _) (Units.ne_zero _),Units.val_zpow_eq_zpow_val,
    count_zpow,HeightOneSpectrum.coe_primeIdealUnit,count_maximal]
  by_cases h : p = q
  · subst q
    simp
  · simp [h,Ne.symm h]

lemma cofactor_le (P : PrimePowerCofactor n p) : P.fullCofactor ≤ n := by
  refine ⟨?_,Set.Subset.rfl⟩
  change P.𝔪 ∣ n.finitePart
  rw [P.factorization]
  exact dvd_mul_left _ _

set_option maxHeartbeats 1800000 in
open scoped Classical in
lemma cleared (P : PrimePowerCofactor n p) {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (hi : I ∈ P.fullCofactor.coprimeSubgroup) : outside {p} I ∈ n.coprimeSubgroup := by
  intro q hq
  rw [outside_count]
  split_ifs with h
  · rfl
  · apply hi
    apply (finiteExponent_pos_iff_dvd _ _).mpr
    have hd := (finiteExponent_pos_iff_dvd n q).mp hq
    rw [P.factorization] at hd
    rcases q.prime.dvd_or_dvd hd with hq' | hq'
    · have hh := q.prime.dvd_of_dvd_pow hq'
      exact (h (Finset.mem_singleton.mpr (HeightOneSpectrum.ext
        (p.isMaximal.eq_of_le q.isPrime.ne_top (Ideal.dvd_iff_le.mp hh)).symm))).elim
    · exact hq'

set_option maxHeartbeats 1800000 in
lemma common_cofactor (P : PrimePowerCofactor n p) (d : Modulus K)
    (hd : ¬ p.asIdeal ∣ d.finitePart) : n ⊓ d ≤ P.fullCofactor := by
  have hc : IsCoprime p.asIdeal (n ⊓ d).finitePart := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra h
    apply hd
    apply dvd_trans _ (show n ⊓ d ≤ d from inf_le_right).1
    exact Ideal.dvd_iff_le.mpr (le_sup_right.trans (p.isMaximal.eq_of_le h le_sup_left).ge)
  refine ⟨?_,(show n ⊓ d ≤ n from inf_le_left).2⟩
  change (n ⊓ d).finitePart ∣ P.𝔪
  apply (show IsCoprime (n ⊓ d).finitePart (p.asIdeal ^ P.t) from hc.symm.pow_right).dvd_of_dvd_mul_left
  rw [← P.factorization]
  exact (show n ⊓ d ≤ n from inf_le_left).1

lemma smaller_kernel (n d m : Modulus K)
    (hn : n.IsArtinMapFor L (full K L)) (hd : d.IsArtinMapFor L (full K L)) (he : n ⊓ d ≤ m) :
    m.raySubgroup ≤ (full K L).ker := by
  rintro _ ⟨a,ha,rfl⟩
  have hh := oneModSubgroup_antitone_of_le he ha
  rw [oneMod_inf_eq_sup] at hh
  obtain ⟨b,hb,c,hc,rfl⟩ := Subgroup.mem_sup.mp hh
  rw [map_mul]
  exact (full K L).ker.mul_mem (hn.1.2 ⟨b,hb,rfl⟩) (hd.1.2 ⟨c,hc,rfl⟩)

end NumberField.NFImage
