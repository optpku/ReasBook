/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.Model
import UnitaryCoprimePairs_LiuLu_2026.Ch2.SourceUnitaryGCDProofs
import Mathlib.Data.Nat.Prime.Basic

/-! Elementary divisibility and scaling facts for the variance comparison. -/

namespace Paper

/-- Every version of the pair gcd divides each of its arguments. -/
theorem pairGCD_dvd_left (kind : PairKind) (a b : ℕ) : pairGCD kind a b ∣ a := by
  cases kind with
  | gcd => exact Nat.gcd_dvd_left _ _
  | semi => exact Nat.gcdSemi_dvd _ _
  | unitary => exact (Nat.gcdUnitary_dvd_left _ _).2.1

theorem pairGCD_dvd_right (kind : PairKind) (a b : ℕ) : pairGCD kind a b ∣ b := by
  cases kind with
  | gcd => exact Nat.gcd_dvd_right _ _
  | semi => exact (Nat.isUnitaryDivisor_gcdSemi _ _).2.1
  | unitary => exact (Nat.gcdUnitary_dvd_right _ _).2.1

theorem pairGCD_pos (kind : PairKind) {a b : ℕ} (ha : 0 < a) : 0 < pairGCD kind a b := by
  cases kind with
  | gcd => exact Nat.gcd_pos_of_pos_left b ha
  | semi => exact (Nat.isUnitaryDivisor_gcdSemi _ _).1
  | unitary => exact (Nat.gcdUnitary_dvd_left _ _).1

private theorem unitary_of_mul_coprime {a k : ℕ} (ha : 0 < a) (hc : Nat.Coprime a k) :
    Nat.IsUnitaryDivisor (a*k) a := by
  refine ⟨ha, dvd_mul_right _ _, ?_⟩
  rwa [Nat.mul_div_cancel_left _ ha]

/-- The old common divisors persist when a coordinate is multiplied by a
factor coprime to it. In particular, the event that the pair gcd is one can
only decrease. -/
theorem pairGCD_le_mul_left (kind : PairKind) {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime a k) : pairGCD kind a b ≤ pairGCD kind (a*k) b := by
  cases kind with
  | gcd =>
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hb) (Nat.dvd_gcd
      ((Nat.gcd_dvd_left a b).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _))
  | semi =>
    exact Nat.le_gcdSemi ((Nat.gcdSemi_dvd a b).trans (dvd_mul_right _ _))
      (Nat.isUnitaryDivisor_gcdSemi _ _)
  | unitary =>
    exact Nat.le_gcdUnitary
      ((Nat.mem_unitaryDivisors _ _).mpr (UnitaryGCDProperties.unitary_trans
        (Nat.gcdUnitary_dvd_left a b) (unitary_of_mul_coprime ha hc)))
      ((Nat.mem_unitaryDivisors _ _).mpr (Nat.gcdUnitary_dvd_right _ _))

theorem pairGCD_le_mul_right (kind : PairKind) {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime b k) : pairGCD kind a b ≤ pairGCD kind a (b*k) := by
  cases kind with
  | gcd =>
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) (Nat.dvd_gcd
      (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right a b).trans (dvd_mul_right _ _)))
  | semi =>
    exact Nat.le_gcdSemi (Nat.gcdSemi_dvd _ _)
      (UnitaryGCDProperties.unitary_trans (Nat.isUnitaryDivisor_gcdSemi a b) (unitary_of_mul_coprime hb hc))
  | unitary =>
    exact Nat.le_gcdUnitary
      ((Nat.mem_unitaryDivisors _ _).mpr (Nat.gcdUnitary_dvd_left _ _))
      ((Nat.mem_unitaryDivisors _ _).mpr (UnitaryGCDProperties.unitary_trans
        (Nat.gcdUnitary_dvd_right a b) (unitary_of_mul_coprime hb hc)))

/-- When the ordinary gcd is already a common unitary divisor, all three pair
models have that gcd. -/
theorem pairGCD_eq_of_unitary_gcd (kind : PairKind) {a b d : ℕ}
    (hgcd : Nat.gcd a b = d) (ha : Nat.IsUnitaryDivisor a d) (hb : Nat.IsUnitaryDivisor b d) :
    pairGCD kind a b = d := by
  have hle : pairGCD kind a b ≤ d := Nat.le_of_dvd ha.1
    (hgcd ▸ Nat.dvd_gcd (pairGCD_dvd_left kind a b) (pairGCD_dvd_right kind a b))
  apply le_antisymm hle
  cases kind with
  | gcd => exact hgcd.ge
  | semi =>
    exact Nat.le_gcdSemi ha.2.1 hb
  | unitary =>
    exact Nat.le_gcdUnitary ((Nat.mem_unitaryDivisors _ _).mpr ha)
      ((Nat.mem_unitaryDivisors _ _).mpr hb)

theorem pairGCD_scaled_coprime (kind : PairKind) {d a b : ℕ} (hd : 0 < d)
    (hab : Nat.Coprime a b) (ha : Nat.Coprime d a) (hb : Nat.Coprime d b) :
    pairGCD kind (d*a) (d*b) = d :=
  pairGCD_eq_of_unitary_gcd kind (by rw [Nat.gcd_mul_left, hab.gcd_eq_one, mul_one])
    (unitary_of_mul_coprime hd ha) (unitary_of_mul_coprime hd hb)

theorem pairGCD_eq_one_of_coprime (kind : PairKind) {a b : ℕ} (hab : Nat.Coprime a b) :
    pairGCD kind a b = 1 := by
  have h := Nat.dvd_gcd (pairGCD_dvd_left kind a b) (pairGCD_dvd_right kind a b)
  rw [hab.gcd_eq_one] at h
  exact Nat.dvd_one.mp h

end Paper
