/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

/-!
# Eisenstein floor sum (`t = ∑ j * a / p`)

The integer datum `t = ∑_{j = 1}^{(p - 1)/2} ⌊j * a / p⌋` used in Theorem 12.1.3, together with
its normal form on mathlib's canonical interval `Ico 1 (p / 2).succ` and the bridge to
`ZMod.eisenstein_lemma` for odd natural arguments.
-/

open Finset

namespace legendreSym

public section

/-- The Eisenstein floor sum `t = ∑_{j = 1}^{(p - 1)/2} ⌊j * a / p⌋`, written as
`∑_{j ∈ Ico 1 (p / 2).succ} (j : ℤ) * a / p` in mathlib's canonical index interval
(which agrees with the source interval for odd `p`). -/
def eisensteinFloorSum (p : ℕ) (a : ℤ) : ℤ :=
  ∑ j ∈ Ico 1 (p / 2).succ, (j : ℤ) * a / p

/-- Normal form of `eisensteinFloorSum`: the sum of `(j : ℤ) * a / p` over
`Finset.Ico 1 (p / 2).succ`. -/
theorem eisensteinFloorSum_apply (p : ℕ) (a : ℤ) :
    eisensteinFloorSum p a = ∑ j ∈ Ico 1 (p / 2).succ, (j : ℤ) * a / p := by
      unfold eisensteinFloorSum
      rfl

/-- The sum at zero vanishes. -/
theorem eisensteinFloorSum_zero (p : ℕ) : eisensteinFloorSum p 0 = 0 := by
  simp [eisensteinFloorSum]

/-- Negating a nonzero residue negates each floor and subtracts one. -/
theorem eisensteinFloorSum_neg_eq_sub (p : ℕ) [Fact p.Prime] {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) :
    eisensteinFloorSum p (-a) = -eisensteinFloorSum p a - ((p / 2 : ℕ) : ℤ) := by
      have hp : p.Prime := Fact.out
      have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
      rw [eisensteinFloorSum, eisensteinFloorSum]
      have hsum : (∑ j ∈ Ico 1 (p / 2).succ, (j : ℤ) * -a / p) =
          ∑ j ∈ Ico 1 (p / 2).succ, (-((j : ℤ) * a / p) - 1) := by
        apply sum_congr rfl
        intro j hj
        have hjb := mem_Ico.mp hj
        have hjlt : j < p := (Nat.lt_succ_iff.mp hjb.2).trans_lt (Nat.div_lt_self hp.pos (by decide))
        have hnd : ¬ (p : ℤ) ∣ (j : ℤ) * a := by
          intro h
          have hjz : (j : ZMod p) ≠ 0 := by
            intro hzero
            have hjdvd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
            exact (not_le_of_gt hjlt) (Nat.le_of_dvd (by omega) hjdvd)
          have hza : (a : ZMod p) ≠ 0 := fun hzero => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hzero)
          apply mul_ne_zero hjz hza
          simpa only [Int.cast_mul, Int.cast_natCast] using
            (ZMod.intCast_zmod_eq_zero_iff_dvd ((j : ℤ) * a) p).mpr h
        rw [mul_neg, Int.neg_ediv, if_neg hnd, Int.sign_eq_one_of_pos hpz]
      rw [hsum, sum_sub_distrib, sum_neg_distrib]
      simp [Nat.succ_eq_add_one]

/-- For every integer argument, the canonical index range `1, …, p / 2` of `eisensteinFloorSum`
agrees with the source range `1, …, (p - 1) / 2`. -/
theorem eisensteinFloorSum_source_interval {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) :
    eisensteinFloorSum p a = ∑ j ∈ Ico 1 ((p - 1) / 2).succ, (j : ℤ) * a / p := by
      have hp : p.Prime := Fact.out
      have h := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
      have hh : p / 2 = (p - 1) / 2 := by omega
      unfold eisensteinFloorSum
      rw [← hh]

/-- Canonical natural-argument bridge to mathlib's `ZMod.eisenstein_lemma`: for an odd natural
argument `a` not divisible by `p`, the Legendre symbol is `(-1)` raised to the floor sum. -/
theorem eisensteinFloorSum_eq_mathlib {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℕ}
    (ha2 : a % 2 = 1) (ha0 : (a : ZMod p) ≠ 0) :
    legendreSym p (a : ℤ) = (-1 : ℤ) ^ (eisensteinFloorSum p (a : ℤ)).natAbs := by
      rw [ZMod.eisenstein_lemma hp2 ha2 ha0, eisensteinFloorSum_apply]
      congr 1
      have hh : (↑(∑ x ∈ Ico 1 (p / 2).succ, x * a / p) : ℤ) =
          ∑ x ∈ Ico 1 (p / 2).succ, (x : ℤ) * a / p := by
        push_cast
        rfl
      exact (Int.natAbs_natCast _).symm.trans (congrArg Int.natAbs hh)

end

end legendreSym
