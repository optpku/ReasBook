/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Theorem_12_1_3_EisensteinSum
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Theorem_12_1_1
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Theorem 12.1.3 (Shoup, §12.1 "The Legendre symbol")

For an odd prime `p` and a nonnegative integer `a` with `gcd(a, 2p) = 1`, the Legendre symbol
satisfies `(a | p) = (-1)^t`, where `t = ∑_{j = 1}^{(p - 1)/2} ⌊j * a / p⌋` is
`eisensteinFloorSum p a`; moreover `(2 | p) = (-1)^((p ^ 2 - 1)/8)`.

Translation dictionary: `(a | p)` is the integer-valued `legendreSym p (a : ℤ)`, where `a`
is taken in the least nonnegative residue class (`legendreSym` only depends on `a` modulo `p`,
and nonnegative `a` is the range on which `eisensteinFloorSum` computes the source's floor
`⌊j * a / p⌋`). Since `p` is odd, `gcd(a, 2p) = 1` is exactly `Odd a ∧ ¬ p ∣ a` (coprimality
with the factor `2` says `a` is odd, and coprimality with `p` says `p ∤ a`); the floor
`⌊j * a / p⌋` is integer division `(j : ℤ) * a / p` of mathlib (which floors for nonnegative
`a`); the index range is kept as mathlib's canonical `Finset.Ico 1 (p / 2).succ` and, via
`eisensteinFloorSum_source_interval`, as the source interval `Finset.Ico 1 ((p - 1) / 2).succ`.
For nonnegative `a` the sum `t = eisensteinFloorSum p (a : ℤ)` is nonnegative and the source's
`(-1)^t` is recorded as `(-1 : ℤ) ^ (eisensteinFloorSum p a).toNat`. The exponent
`(p ^ 2 - 1) / 8` is natural number division, matching the source's integer exponent because
`8 ∣ p ^ 2 - 1` for odd `p`.
-/

open Finset

namespace legendreSym

public section

/-- Theorem 12.1.3 (1): for an odd prime `p` and an odd nonnegative integer `a` not divisible by
`p`, `(a | p) = (-1) ^ t` with the Eisenstein floor sum
`t = ∑_{j = 1}^{(p - 1)/2} ⌊j * a / p⌋ = eisensteinFloorSum p a`. The general `gcd(a, 2p) = 1`
form of the source is `eisenstein_floor_sum_legendre_of_gcd`. -/
theorem eisenstein_floor_sum_legendre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha0 : 0 ≤ a) (ha2 : Odd a) (ha : ¬ (p : ℤ) ∣ a) :
    legendreSym p a = (-1 : ℤ) ^ (eisensteinFloorSum p a).toNat := by
      let b := a.toNat
      have hab : (b : ℤ) = a := Int.toNat_of_nonneg ha0
      have hodd : b % 2 = 1 := by
        apply Nat.odd_iff.mp
        have hh := Int.natAbs_odd.mpr ha2
        rwa [← hab, Int.natAbs_natCast] at hh
      have ha' : (b : ZMod p) ≠ 0 := by
        intro hz
        apply ha
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        rw [← hab, Int.cast_natCast]
        exact hz
      have hn : 0 ≤ eisensteinFloorSum p a := by
        rw [eisensteinFloorSum_apply]
        exact Finset.sum_nonneg fun _ _ => Int.ediv_nonneg (Int.mul_nonneg (by positivity) ha0) (by positivity)
      rw [← hab, eisensteinFloorSum_eq_mathlib hp2 hodd ha', hab]
      congr 1
      exact_mod_cast (Int.natAbs_of_nonneg hn).trans (Int.toNat_of_nonneg hn).symm

/-- Auxiliary `gcd` form of Theorem 12.1.3 (1): the source hypothesis `gcd(a, 2p) = 1` for an
odd prime `p` is exactly `Odd a ∧ ¬ p ∣ a`, so the Legendre symbol is `(-1)^t` under the
literal `Nat.Coprime a.natAbs (2 * p)` hypothesis and `a ≥ 0`. -/
theorem eisenstein_floor_sum_legendre_of_gcd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha0 : 0 ≤ a) (hgcd : Nat.Coprime a.natAbs (2 * p)) :
    legendreSym p a = (-1 : ℤ) ^ (eisensteinFloorSum p a).toNat := by
      have ho : Odd a := Int.natAbs_odd.mp (Nat.coprime_two_right.mp hgcd.coprime_mul_right_right)
      have hcop : p.Coprime a.natAbs := by
        have hc : a.natAbs.Coprime (p * 2) := by simpa only [Nat.mul_comm 2] using hgcd
        exact hc.coprime_mul_right_right.symm
      have hnd : ¬ (p : ℤ) ∣ a := by
        intro ha
        exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hcop
          (Int.natAbs_dvd_natAbs.mpr ha)
      exact eisenstein_floor_sum_legendre hp2 ha0 ho hnd

/-- Auxiliary canonical normal form for Theorem 12.1.3 (2): the value `legendreSym p 2` is `χ₈ p`
(mathlib's `legendreSym.at_two`). -/
theorem at_two_eq_chiEight {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 2 = ZMod.χ₈ p := by
      exact legendreSym.at_two hp2

/-- Corollary of Theorem 12.1.3 (1): a nonnegative odd `a` is a quadratic residue modulo the odd
prime `p` exactly when the Eisenstein floor sum `t = eisensteinFloorSum p a` is even. -/
theorem isSquare_intCast_iff_even_floorSum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha0 : 0 ≤ a) (ha2 : Odd a) (ha : ¬ (p : ℤ) ∣ a) :
    IsSquare (a : ZMod p) ↔ 2 ∣ eisensteinFloorSum p a := by
      rw [← legendreSym.eq_one_iff _ ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mpr ha),
        eisenstein_floor_sum_legendre hp2 ha0 ha2 ha, neg_one_pow_eq_one_iff_even (by decide)]
      have hn : 0 ≤ eisensteinFloorSum p a := by
        rw [eisensteinFloorSum_apply]
        exact Finset.sum_nonneg fun _ _ => Int.ediv_nonneg (Int.mul_nonneg (by positivity) ha0) (by positivity)
      have hh : (eisensteinFloorSum p a).toNat = (eisensteinFloorSum p a).natAbs := by
        exact_mod_cast (Int.toNat_of_nonneg hn).trans (Int.natAbs_of_nonneg hn).symm
      rw [hh, Int.natAbs_even, even_iff_two_dvd]

/-- The exponent is an integer, including when a is negative. -/
theorem eisenstein_floor_sum_legendre_signed {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a : ℤ) (h : Nat.Coprime a.natAbs (2*p)) :
    legendreSym p a = (((-1 : ℤˣ) ^ eisensteinFloorSum p a : ℤˣ) : ℤ) := by
      have hcop (a : ℤ) (hgcd : a.natAbs.Coprime (2 * p)) : ¬ (p : ℤ) ∣ a := by
        have hc : a.natAbs.Coprime (p * 2) := by simpa only [Nat.mul_comm 2] using hgcd
        intro hd
        exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hc.coprime_mul_right_right.symm
          (Int.natAbs_dvd_natAbs.mpr hd)
      have hpos (b : ℤ) (hb : 0 ≤ b) (hc : b.natAbs.Coprime (2*p)) :
          legendreSym p b = (↑(eisensteinFloorSum p b).negOnePow : ℤ) := by
        rw [eisenstein_floor_sum_legendre_of_gcd hp2 hb hc]
        have hn : 0 ≤ eisensteinFloorSum p b := by
          rw [eisensteinFloorSum_apply]
          exact Finset.sum_nonneg fun _ _ => Int.ediv_nonneg (Int.mul_nonneg (by positivity) hb) (by positivity)
        have hz := Int.toNat_of_nonneg hn
        exact (Int.coe_negOnePow_natCast _).symm.trans (congrArg (fun z : ℤ => (↑z.negOnePow : ℤ)) hz)
      change legendreSym p a = (↑(eisensteinFloorSum p a).negOnePow : ℤ)
      by_cases ha : 0 ≤ a
      · exact hpos a ha h
      · let b := -a
        have hba : a = -b := by simp [b]
        have hb : 0 ≤ b := by omega
        have hC : b.natAbs.Coprime (2*p) := by simpa [b] using h
        rw [hba, eisensteinFloorSum_neg_eq_sub p (hcop b hC), Int.negOnePow_sub, Int.negOnePow_neg, Units.val_mul]
        rw [show -b = (-1) * b by ring, legendreSym.mul, hpos b hb hC, legendreSym.at_neg_one hp2]
        have hp := (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : p.Prime)).mpr hp2
        rw [ZMod.χ₄_eq_neg_one_pow hp, Int.coe_negOnePow_natCast]
        ring

end

end legendreSym
