/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_78
public import NumberFields_Keune_2023.Ch15.Theorem_15_81_ConductorUnits

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise WithZero
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFResidue
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFExist
open InfinitePlace MulAction
variable [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The congruence subgroup for one finite factor of the modulus. -/
def primary (m : Modulus K) (p : HeightOneSpectrum (𝓞 K)) : Subgroup Kˣ :=
  (ofIdeal (p.asIdeal ^ m.finiteExponent p) (pow_ne_zero _ p.ne_bot)).oneModSubgroup

lemma primary_le {m n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
    (h : p.asIdeal ^ m.finiteExponent p ∣ n.finitePart) :
    n.oneModSubgroup ≤ primary m p :=
  oneModSubgroup_antitone_of_le (show ofIdeal _ (pow_ne_zero _ p.ne_bot) ≤ n from
    ⟨h,Set.empty_subset _⟩)

set_option maxHeartbeats 1800000 in
lemma primary_other {m : Modulus K} {p q : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor m p) (h : q ≠ p) :
    P.fullCofactor.oneModSubgroup ≤ primary m q := by
  apply primary_le
  have hc : IsCoprime q.asIdeal p.asIdeal := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra ht
    exact h (HeightOneSpectrum.ext ((q.isMaximal.eq_of_le ht le_sup_left).trans
      (p.isMaximal.eq_of_le ht le_sup_right).symm))
  have hd := (power_bound m q _).mpr le_rfl
  rw [P.factorization] at hd
  exact (hc.pow_left.pow_right).dvd_of_dvd_mul_left hd

set_option maxHeartbeats 1800000 in
lemma finite_factor (m : Modulus K) (p : HeightOneSpectrum (𝓞 K))
    (P : PrimePowerCofactor m p) (A : FiniteArtinSymbol K L p) (a : Kˣ) :
    ∃ b ∈ P.fullCofactor.oneModSubgroup, b / a ∈ primary m p ∧
      A.toFun (Units.map (algebraMap K (p.adicCompletion K)) a) =
        (full K L (p.normalizedPrincipalIdeal K b))⁻¹ := by
  obtain ⟨n,Q,φ,hφ,hU,h⟩ := A.isArtin
  have hd : ¬ p.asIdeal ∣ (P.fullCofactor ⊔ Q.fullCofactor).finitePart := by
    rw [← finiteExponent_pos_iff_dvd,finiteExponent_sup_eq,lt_max_iff]
    exact fun h => h.elim (fun h => P.not_dvd_cofactor
      ((finiteExponent_pos_iff_dvd P.fullCofactor p).mp h))
      (fun h => Q.not_dvd_cofactor ((finiteExponent_pos_iff_dvd Q.fullCofactor p).mp h))
  letI : p.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let j : Kˣ →* (p.adicCompletion K)ˣ := Units.map (algebraMap K (p.adicCompletion K))
  obtain ⟨b,hb,hx,_⟩ := approximate_pair p p _ hd (j a) (max P.t Q.t) 1
  rw [oneMod_sup_eq_inf] at hb
  have close (t : ℕ) (ht : t ≤ max P.t Q.t) : (j b).val ∈ closeSet p t (j a) :=
    ⟨hx.1,hx.2.trans (WithZero.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast ht)))⟩
  refine ⟨b,hb.1,?_,?_⟩
  · unfold primary
    have he : 0 < m.finiteExponent p := P.ht_eq ▸ P.ht
    rw [global_iff p _ _ he,principal p _ he]
    change Valued.v ((j (b / a)).val - 1) ≤ _
    rw [map_div,Units.val_div_eq_div_val]
    exact (close _ (by rw [← P.ht_eq]; exact le_max_left _ _)).2
  · have hh := close_in_kernel p Q.ht hU (j a) (j b) (close _ (le_max_right _ _))
    exact hh.symm.trans ((h ⟨b,hb.2⟩).trans (shifted Q φ hφ _))

end NumberField.NFResidue
