/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Thue's lemma

An integer congruence with a small nonzero multiplier admits a representative whose absolute value
is smaller than a prescribed bound.
-/

public section

open Int

namespace ReasLib

/-- Thue's lemma: if `n, b, rStar, tStar` are integers with `0 < rStar`, `rStar ≤ n`, and
`n < rStar * tStar`, then there exist integers `r` and `t` such that `r ≡ b * t` modulo `n`,
`|r| < rStar`, and `0 < |t| < tStar`. -/
theorem thue_lemma (n b rStar tStar : ℤ) (hr : 0 < rStar) (hn : rStar ≤ n)
    (h : n < rStar * tStar) :
    ∃ r t : ℤ, Int.ModEq n r (b * t) ∧ r.natAbs < rStar.natAbs ∧ 0 < t.natAbs ∧
      t.natAbs < tStar.natAbs :=
  by
    have hnpos : 0 < n := lt_of_lt_of_le hr hn
    have htpos : 0 < tStar := by
      by_cases hh : 0 < tStar
      · exact hh
      · have hnon := Int.mul_le_mul_of_nonneg_left (le_of_not_gt hh) hr.le
        omega
    let f : Fin rStar.toNat × Fin tStar.toNat → Fin n.toNat := fun x ↦
      ⟨((b * (x.2.val : ℤ) - (x.1.val : ℤ)) % n).toNat, by
        exact (Int.toNat_lt_toNat hnpos).mpr (Int.emod_lt_of_pos _ hnpos)⟩
    have hcard : Fintype.card (Fin n.toNat) < Fintype.card (Fin rStar.toNat × Fin tStar.toNat) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
      apply Int.ofNat_lt.mp
      simpa only [Int.natCast_mul, Int.toNat_of_nonneg hnpos.le, Int.toNat_of_nonneg hr.le,
        Int.toNat_of_nonneg htpos.le] using h
    obtain ⟨x, y, hxy, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hfeq' := congrArg Fin.val hfeq
    change ((b * (x.2.val : ℤ) - (x.1.val : ℤ)) % n).toNat =
      ((b * (y.2.val : ℤ) - (y.1.val : ℤ)) % n).toNat at hfeq'
    have hx := Int.emod_nonneg (b * (x.2.val : ℤ) - (x.1.val : ℤ)) hnpos.ne'
    have hy := Int.emod_nonneg (b * (y.2.val : ℤ) - (y.1.val : ℤ)) hnpos.ne'
    have hcong : Int.ModEq n (b * (x.2.val : ℤ) - (x.1.val : ℤ)) (b * (y.2.val : ℤ) - (y.1.val : ℤ)) := by
      change _ % n = _ % n
      omega
    let r : ℤ := (x.1.val : ℤ) - (y.1.val : ℤ)
    let t : ℤ := (x.2.val : ℤ) - (y.2.val : ℤ)
    have hm : Int.ModEq n r (b * t) := by
      apply Int.modEq_iff_dvd.mpr
      change n ∣ b * ((x.2.val : ℤ) - (y.2.val : ℤ)) - ((x.1.val : ℤ) - (y.1.val : ℤ))
      rw [Int.mul_sub]
      have he : b * (x.2.val : ℤ) - b * (y.2.val : ℤ) - ((x.1.val : ℤ) - (y.1.val : ℤ)) =
          -((b * (y.2.val : ℤ) - (y.1.val : ℤ)) - (b * (x.2.val : ℤ) - (x.1.val : ℤ))) := by omega
      rw [he]
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcong
      exact ⟨-k, by rw [hk, Int.mul_neg]⟩
    have hxr := x.1.isLt
    have hyr := y.1.isLt
    have hxt := x.2.isLt
    have hyt := y.2.isLt
    have hrb : r.natAbs < rStar.natAbs := by
      dsimp [r]
      omega
    have htb : t.natAbs < tStar.natAbs := by
      dsimp [t]
      omega
    have htn : t ≠ 0 := by
      intro ht
      have hdiv : n ∣ r := by
        have hd := Int.modEq_iff_dvd.mp hm
        rw [ht, Int.mul_zero, Int.zero_sub] at hd
        obtain ⟨k, hk⟩ := hd
        refine ⟨-k, ?_⟩
        rw [Int.mul_neg, ← hk]
        omega
      have hr0 : r = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (lt_of_lt_of_le hrb (by omega))
      apply hxy
      apply Prod.ext
      · apply Fin.ext
        dsimp [r] at hr0
        omega
      · apply Fin.ext
        dsimp [t] at ht
        omega
    exact ⟨r, t, hm, hrb, Int.natAbs_pos.mpr htn, htb⟩

end ReasLib

end
