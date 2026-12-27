/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77_NormTower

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

lemma power_bound (n : Modulus K) (p : HeightOneSpectrum (𝓞 K)) (t : ℕ) :
    p.asIdeal ^ t ∣ n.finitePart ↔ t ≤ n.finiteExponent p := by
  rw [← Associates.mk_le_mk_iff_dvd, Associates.mk_pow]
  exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr n.finitePart_ne_bot)
    (Associates.irreducible_mk.mpr p.irreducible)

set_option maxHeartbeats 1800000 in
lemma cofactor (n : Modulus K) (p : HeightOneSpectrum (𝓞 K))
    (hp : p.asIdeal ∣ n.finitePart) : Nonempty (PrimePowerCofactor n p) := by
  obtain ⟨J,hJ⟩ := (power_bound n p _).mpr le_rfl
  have h0 : J ≠ ⊥ := by
    intro h
    rw [h,Ideal.mul_bot] at hJ
    exact n.finitePart_ne_bot hJ
  refine ⟨⟨n.finiteExponent p,(finiteExponent_pos_iff_dvd n p).mpr hp,rfl,J,h0,hJ,?_⟩⟩
  rintro ⟨a,ha⟩
  have h : p.asIdeal ^ (n.finiteExponent p + 1) ∣ n.finitePart :=
    ⟨a,by rw [hJ,ha,pow_succ,mul_assoc]⟩
  exact (Nat.not_succ_le_self _) ((power_bound n p _).mp h)

set_option maxHeartbeats 1800000 in
lemma level (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] (p : HeightOneSpectrum (𝓞 K)) :
    ∃ n : Modulus K, Nonempty (PrimePowerCofactor n p) ∧ n.IsArtinMapFor L (full K L) := by
  obtain ⟨d,_,hd⟩ := ram_level K L
  let m := ofIdeal p.asIdeal p.ne_bot
  let n := d ⊔ m
  have h : d ≤ n := le_sup_left
  refine ⟨n,cofactor n p (show m ≤ n from le_sup_right).1,⟨?_,?_⟩,hd.2⟩
  · exact enlarge h hd.1.1
  · exact (Subgroup.map_mono (oneModSubgroup_antitone_of_le h)).trans hd.1.2

variable {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
set_option maxHeartbeats 1800000 in
lemma join_level (P : PrimePowerCofactor n p) (a : P.fullCofactor.oneModSubgroup)
    (ha : Units.map (algebraMap K (p.adicCompletion K)) a.val ∈ localRayUnits p P.t) :
    a.val ∈ n.oneModSubgroup := by
  have h0 : p.asIdeal ^ P.t ≠ ⊥ := pow_ne_zero _ p.ne_bot
  let m := ofIdeal _ h0
  have ha' : a.val ∈ m.oneModSubgroup := by
    rw [show m = ofIdeal _ h0 from rfl, global_iff p P.t h0 P.ht,principal p P.t P.ht]
    exact (mem_localRayUnits_iff_of_pos p P.ht _).mp ha
  have hc : IsCoprime p.asIdeal P.𝔪 := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra h
    exact P.not_dvd_cofactor (Ideal.dvd_iff_le.mpr (le_sup_right.trans
      (p.isMaximal.eq_of_le h le_sup_left).ge))
  have he : n ≤ m ⊔ P.fullCofactor := by
    refine ⟨?_,(show P.fullCofactor ≤ m ⊔ P.fullCofactor from le_sup_right).2⟩
    rw [P.factorization]
    exact (hc.pow_left).mul_dvd (show m ≤ m ⊔ P.fullCofactor from le_sup_left).1
      (show P.fullCofactor ≤ m ⊔ P.fullCofactor from le_sup_right).1
  apply oneModSubgroup_antitone_of_le he
  rw [oneMod_sup_eq_inf]
  exact ⟨ha',a.property⟩

end NumberField.NFIndex
