/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.NoncommCoprod

/-! # Theorem 7 7 1: Unit groups of prime-power residue rings (Shoup, printed Theorem 7.28). -/

@[expose] public section

namespace ANT.Ch7

theorem odd_prime_power_units_cyclic (p e : ℕ) (hp : Nat.Prime p)
    (hodd : p ≠ 2) (he : 0 < e) : IsCyclic (ZMod (p ^ e))ˣ := by
  exact ZMod.isCyclic_units_of_prime_pow p hp hodd e

theorem small_two_power_units_cyclic (e : ℕ) (he : e = 1 ∨ e = 2) :
    IsCyclic (ZMod (2 ^ e))ˣ := by
  exact (ZMod.isCyclic_units_two_pow_iff e).mpr (by omega)

theorem large_two_power_units (e : ℕ) (he : 3 ≤ e) :
    ¬ IsCyclic (ZMod (2 ^ e))ˣ ∧
      Nonempty ((ZMod (2 ^ e))ˣ ≃* Multiplicative (ZMod 2 × ZMod (2 ^ (e - 2)))) := by
  refine ⟨fun h ↦ (by omega : ¬ e ≤ 2) ((ZMod.isCyclic_units_two_pow_iff e).mp h), ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ e by omega)
  rw [add_comm] at hk
  have hkPos : 0 < k := by omega
  subst e
  rw [show k + 2 - 2 = k by omega]
  let R := ZMod (2 ^ (k + 2))
  haveI : NeZero (2 ^ (k + 2) : ℕ) := ⟨by positivity⟩
  have hfour : 4 ∣ (2 ^ (k + 2) : ℕ) :=
    (show (2 ^ 2 : ℕ) ∣ 2 ^ (k + 2) from pow_dvd_pow 2 (by omega))
  haveI : Nontrivial R := (ZMod.nontrivial_iff).mpr (by omega)
  haveI : Nontrivial (ZMod 4) := (ZMod.nontrivial_iff).mpr (by decide)
  let u : Rˣ := -1
  have hw : IsUnit (5 : R) := by
    simpa [R] using (ZMod.isUnit_iff_coprime 5 (2 ^ (k + 2))).2
      ((by decide : Nat.Coprime 5 2).pow_right _)
  let v : Rˣ := hw.unit
  have hu : orderOf u = 2 := by
    rw [← orderOf_units, Units.coe_neg_one, orderOf_neg_one, ringChar.eq (ZMod _) _]
    simp only [if_neg (show (2 ^ (k + 2) : ℕ) ≠ 2 by omega)]
  have hv : orderOf v = 2 ^ k := by
    rw [← orderOf_units, IsUnit.unit_spec]
    have h := ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 2 (by decide)
      (by decide) 1 (by decide) k
    norm_num at h
    exact h
  let H := Subgroup.zpowers u
  let K := Subgroup.zpowers v
  let map4 : Rˣ →* (ZMod 4)ˣ :=
    Units.map (ZMod.castHom hfour (ZMod 4)).toMonoidHom
  have hmapu : map4 u = -1 := by
    apply Units.ext
    change (ZMod.castHom hfour (ZMod 4)) (-1) = -1
    rw [map_neg, map_one]
  have hmapv : map4 v = 1 := by
    apply Units.ext
    change (ZMod.castHom hfour (ZMod 4)) (↑hw.unit : R) = 1
    rw [IsUnit.unit_spec]
    rw [show (5 : R) = (5 : ℕ) by norm_num, map_natCast]
    decide
  have hmapOrder : orderOf (map4 u) = orderOf u := by
    rw [hu, hmapu, ← orderOf_units, Units.coe_neg_one, orderOf_neg_one, ringChar.eq (ZMod 4) 4]
    decide
  have hDisj : Disjoint H K := by
    apply disjoint_iff_inf_le.mpr
    intro w ⟨hwH, hwK⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hwH
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hwK
    have hm : (map4 u) ^ z = 1 := by
      calc
        _ = map4 (u ^ z) := (map_zpow map4 u z).symm
        _ = map4 (v ^ j) := congrArg map4 hj.symm
        _ = _ := by simp [hmapv]
    apply Subgroup.mem_bot.mpr
    apply orderOf_dvd_iff_zpow_eq_one.mp
    rw [← hmapOrder]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hm
  let f : H × K →* Rˣ := H.subtype.noncommCoprod K.subtype (fun _ _ ↦ Commute.all _ _)
  have hf : Function.Injective f := by
    apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
    exact ⟨Subtype.val_injective, Subtype.val_injective, by simpa using hDisj⟩
  have hH : Nat.card H = 2 := (Nat.card_zpowers u).trans hu
  have hK : Nat.card K = 2 ^ k := (Nat.card_zpowers v).trans hv
  have hcard : Nat.card (H × K) = Nat.card Rˣ := by
    rw [Nat.card_prod, hH, hK, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k + 2)]
    simp only [Nat.reduceSubDiff, Nat.mul_one]
    exact (pow_succ' 2 k).symm
  let eHK := MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  let eH : Multiplicative (ZMod 2) ≃* H :=
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hH.symm).toAddEquiv).trans
      (zmodCyclicMulEquiv inferInstance)
  let eK : Multiplicative (ZMod (2 ^ k)) ≃* K :=
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hK.symm).toAddEquiv).trans
      (zmodCyclicMulEquiv inferInstance)
  let eProd : Multiplicative (ZMod 2 × ZMod (2 ^ k)) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ k)) :=
    { toFun := fun x ↦ (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun := fun x ↦ Multiplicative.ofAdd (x.1.toAdd, x.2.toAdd)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨(eProd.trans ((eH.prodCongr eK).trans eHK)).symm⟩

end ANT.Ch7

end
