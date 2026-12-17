/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Ch2.Remark_2_1_4
import Mathlib.Data.Nat.GCD.Basic

/-! Exact proofs of all six source properties in Remark 2.1.4.
The four new equivalences are proved from unitary divisibility and maximality;
no equivalence or quotient characterization is assumed. -/
namespace UnitaryGCDProperties

/-- Unitary divisibility is transitive. -/
theorem unitary_trans {n m d : ℕ} (hd : Nat.IsUnitaryDivisor m d)
    (hm : Nat.IsUnitaryDivisor n m) : Nat.IsUnitaryDivisor n d := by
  refine ⟨hd.1, hd.2.1.trans hm.2.1, ?_⟩
  rw [← Nat.div_mul_div hm.2.1 hd.2.1]
  exact (hm.2.2.coprime_dvd_left hd.2.1).mul_right hd.2.2

/-- A unitary divisor remains unitary in any intermediate divisor containing it. -/
theorem unitary_down {n m d : ℕ} (hd : Nat.IsUnitaryDivisor n d)
    (hdm : d ∣ m) (hmn : m ∣ n) : Nat.IsUnitaryDivisor m d :=
  ⟨hd.1, hdm, hd.2.2.coprime_dvd_right (Nat.div_dvd_div hdm hmn)⟩

/-- Unitary divisors are closed under lcm. -/
theorem unitary_lcm {n d e : ℕ} (hd : Nat.IsUnitaryDivisor n d)
    (he : Nat.IsUnitaryDivisor n e) : Nat.IsUnitaryDivisor n (Nat.lcm d e) := by
  have hL : Nat.lcm d e ∣ n := Nat.lcm_dvd hd.2.1 he.2.1
  refine ⟨Nat.lcm_pos hd.1 he.1, hL, ?_⟩
  have hcD : Nat.Coprime d (n / Nat.lcm d e) :=
    hd.2.2.coprime_dvd_right (Nat.div_dvd_div_left hL (Nat.dvd_lcm_left d e))
  have hcE : Nat.Coprime e (n / Nat.lcm d e) :=
    he.2.2.coprime_dvd_right (Nat.div_dvd_div_left hL (Nat.dvd_lcm_right d e))
  exact (hcD.mul_left hcE).coprime_dvd_left (Nat.lcm_dvd_mul d e)

/-- Dividing a unitary divisor and its ambient integer by the same divisor
preserves unitary divisibility. -/
theorem unitary_quotient {n g d : ℕ} (hg : Nat.IsUnitaryDivisor n g)
    (hd : 0 < d) (hdg : d ∣ g) : Nat.IsUnitaryDivisor (n/d) (g/d) := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd hg.1 hdg) hd,
    Nat.div_dvd_div hdg hg.2.1, ?_⟩
  rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hdg]
  exact hg.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hdg)

/-- A unitary divisor in the quotient lifts by multiplication. -/
theorem unitary_lift_product {n d e : ℕ} (hd : Nat.IsUnitaryDivisor n d)
    (he : Nat.IsUnitaryDivisor (n / d) e) : Nat.IsUnitaryDivisor n (d * e) := by
  refine ⟨Nat.mul_pos hd.1 he.1, Nat.mul_dvd_of_dvd_div hd.2.1 he.2.1, ?_⟩
  rw [← Nat.div_div_eq_div_mul]
  exact (hd.2.2.coprime_dvd_right (Nat.div_dvd_of_dvd he.2.1)).mul_left he.2.2

/-- The source semi-unitary divisor equivalence. -/
theorem semiUnitaryDivisorIff_proof : semiUnitaryDivisorIff := by
  intro a b d ha hb hd
  constructor
  · intro h
    exact ⟨h.2.1.trans (Nat.gcdSemi_dvd a b),
      unitary_trans h (Nat.isUnitaryDivisor_gcdSemi a b)⟩
  · rintro ⟨hda, hdb⟩
    have hG := Nat.isUnitaryDivisor_gcdSemi a b
    have hL := unitary_lcm hdb hG
    have hLle : Nat.lcm d (Nat.gcdSemi a b) ≤ Nat.gcdSemi a b :=
      Nat.le_gcdSemi (Nat.lcm_dvd hda (Nat.gcdSemi_dvd a b)) hL
    have hGe : Nat.gcdSemi a b ≤ Nat.lcm d (Nat.gcdSemi a b) :=
      Nat.le_of_dvd hL.1 (Nat.dvd_lcm_right d (Nat.gcdSemi a b))
    have hEq : Nat.lcm d (Nat.gcdSemi a b) = Nat.gcdSemi a b :=
      Nat.le_antisymm hLle hGe
    have hdG : d ∣ Nat.gcdSemi a b := by
      rw [← hEq]
      exact Nat.dvd_lcm_left _ _
    exact unitary_down hdb hdG hG.2.1

/-- The source common-unitary divisor equivalence. -/
theorem commonUnitaryDivisorIff_proof : commonUnitaryDivisorIff := by
  intro a b d ha hb hd
  constructor
  · intro h
    exact ⟨unitary_trans h (Nat.gcdUnitary_dvd_left a b),
      unitary_trans h (Nat.gcdUnitary_dvd_right a b)⟩
  · rintro ⟨hda, hdb⟩
    have hGa := Nat.gcdUnitary_dvd_left a b
    have hGb := Nat.gcdUnitary_dvd_right a b
    have hLa := unitary_lcm hda hGa
    have hLb := unitary_lcm hdb hGb
    have hLle : Nat.lcm d (Nat.gcdUnitary a b) ≤ Nat.gcdUnitary a b :=
      Nat.le_gcdUnitary ((Nat.mem_unitaryDivisors _ _).mpr hLa)
        ((Nat.mem_unitaryDivisors _ _).mpr hLb)
    have hGe : Nat.gcdUnitary a b ≤ Nat.lcm d (Nat.gcdUnitary a b) :=
      Nat.le_of_dvd hLa.1 (Nat.dvd_lcm_right d (Nat.gcdUnitary a b))
    have hEq : Nat.lcm d (Nat.gcdUnitary a b) = Nat.gcdUnitary a b :=
      Nat.le_antisymm hLle hGe
    have hdG : d ∣ Nat.gcdUnitary a b := by
      rw [← hEq]
      exact Nat.dvd_lcm_left _ _
    exact unitary_down hda hdG hGa.2.1

/-- The source semi-unitary quotient characterization. -/
theorem semiQuotientIff_proof : semiQuotientIff := by
  intro a b d ha hb hd
  constructor
  · intro heq
    subst d
    have hG := Nat.isUnitaryDivisor_gcdSemi a b
    have hGa := Nat.gcdSemi_dvd a b
    refine ⟨hGa, hG, ?_⟩
    let e := Nat.gcdSemi (a / Nat.gcdSemi a b) (b / Nat.gcdSemi a b)
    have he := Nat.isUnitaryDivisor_gcdSemi (a / Nat.gcdSemi a b) (b / Nat.gcdSemi a b)
    have hea := Nat.gcdSemi_dvd (a / Nat.gcdSemi a b) (b / Nat.gcdSemi a b)
    have hbound : Nat.gcdSemi a b * e ≤ Nat.gcdSemi a b :=
      Nat.le_gcdSemi (Nat.mul_dvd_of_dvd_div hGa hea) (unitary_lift_product hG he)
    have he1 : e ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_one] using hbound) hG.1
    exact Nat.le_antisymm he1 he.1
  · rintro ⟨hda, hdb, hquot⟩
    have hdG := (semiUnitaryDivisorIff_proof a b d ha hb hd).mpr ⟨hda, hdb⟩
    have hG := Nat.isUnitaryDivisor_gcdSemi a b
    have hGa := Nat.gcdSemi_dvd a b
    have he := unitary_quotient hG hd hdG.2.1
    have he_le : Nat.gcdSemi a b / d ≤ 1 := by
      rw [← hquot]
      exact Nat.le_gcdSemi (Nat.div_dvd_div hdG.2.1 hGa) he
    have hGle : Nat.gcdSemi a b ≤ d := by
      calc Nat.gcdSemi a b = d * (Nat.gcdSemi a b / d) := (Nat.mul_div_cancel' hdG.2.1).symm
           _ ≤ d*1 := Nat.mul_le_mul_left d he_le
           _ = d := Nat.mul_one d
    exact Nat.le_antisymm (Nat.le_of_dvd hG.1 hdG.2.1) hGle

/-- The source common-unitary quotient characterization. -/
theorem unitaryQuotientIff_proof : unitaryQuotientIff := by
  intro a b d ha hb hd
  constructor
  · intro heq
    subst d
    have hGa := Nat.gcdUnitary_dvd_left a b
    have hGb := Nat.gcdUnitary_dvd_right a b
    refine ⟨hGa, hGb, ?_⟩
    let e := Nat.gcdUnitary (a / Nat.gcdUnitary a b) (b / Nat.gcdUnitary a b)
    have hea := Nat.gcdUnitary_dvd_left (a / Nat.gcdUnitary a b) (b / Nat.gcdUnitary a b)
    have heb := Nat.gcdUnitary_dvd_right (a / Nat.gcdUnitary a b) (b / Nat.gcdUnitary a b)
    have hbound : Nat.gcdUnitary a b * e ≤ Nat.gcdUnitary a b :=
      Nat.le_gcdUnitary
        ((Nat.mem_unitaryDivisors _ _).mpr (unitary_lift_product hGa hea))
        ((Nat.mem_unitaryDivisors _ _).mpr (unitary_lift_product hGb heb))
    have he1 : e ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_one] using hbound) hGa.1
    exact Nat.le_antisymm he1 hea.1
  · rintro ⟨hda, hdb, hquot⟩
    have hdG := (commonUnitaryDivisorIff_proof a b d ha hb hd).mpr ⟨hda, hdb⟩
    have hGa := Nat.gcdUnitary_dvd_left a b
    have hGb := Nat.gcdUnitary_dvd_right a b
    have hea := unitary_quotient hGa hd hdG.2.1
    have heb := unitary_quotient hGb hd hdG.2.1
    have he_le : Nat.gcdUnitary a b / d ≤ 1 := by
      rw [← hquot]
      exact Nat.le_gcdUnitary ((Nat.mem_unitaryDivisors _ _).mpr hea)
        ((Nat.mem_unitaryDivisors _ _).mpr heb)
    have hGle : Nat.gcdUnitary a b ≤ d := by
      calc Nat.gcdUnitary a b = d * (Nat.gcdUnitary a b / d) := (Nat.mul_div_cancel' hdG.2.1).symm
           _ ≤ d*1 := Nat.mul_le_mul_left d he_le
           _ = d := Nat.mul_one d
    exact Nat.le_antisymm (Nat.le_of_dvd hGa.1 hdG.2.1) hGle

/-- Complete six-clause source statement, including the previously proved
asymmetry and symmetry examples. -/
theorem Statement_proof : Statement :=
  ⟨semiAsymmetry_proof, semiUnitaryDivisorIff_proof, semiQuotientIff_proof,
    unitarySymmetry_proof, commonUnitaryDivisorIff_proof, unitaryQuotientIff_proof⟩

end UnitaryGCDProperties
