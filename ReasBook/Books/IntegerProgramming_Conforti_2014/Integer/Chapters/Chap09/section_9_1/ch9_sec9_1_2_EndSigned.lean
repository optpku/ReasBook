/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndLimit

namespace FlatnessBits.EndSigned
open Binary BitRoutine GraphJoin FieldBranch FieldOps RowArithmetic RowDigit
open MatrixCommit (copyBits copy_spec)
attribute [local irreducible] RowDivide.divmod sub
variable {x : Bits} {a b : BitRoutine} {i d : ℤ}

def absCode := tag false ChildRestore.strip

theorem magnitude (i : ℤ) : absCode.Emits (integer i) (integer i.natAbs) := by
  have e : integer (i.natAbs : ℤ) = false :: natural i.natAbs := by
    rw [integer,Int.natAbs_natCast,decide_eq_false (not_lt_of_ge (Int.natCast_nonneg _))]
  rw [e]
  apply tagged
  unfold integer
  apply selected
  cases decide (i < 0) <;> exact copy_spec _

def neg (a : BitRoutine) := sub (constInt 0) a

theorem negated (ha : a.Emits x (integer i)) : (neg a).Emits x (integer (-i)) := by
  simpa only [zero_sub,neg] using subtracted (constant 0 _) ha

def correction := (drop.seq VectorNonzero.routine).seq
  (branch (constInt 0) (constInt 1))
def signed := branch peek (sub (neg peek) correction)

theorem adjusted (q r : ℕ) :
    correction.Emits (pair q r) (integer (if r = 0 then 0 else 1)) := by
  have h := RowFilter.not_zero (r : ℤ)
  simp only [ne_eq,Int.natCast_eq_zero] at h
  refine chain (chain (dropped _ _) h) ?_
  by_cases e : r = 0
  · rw [if_pos e,decide_eq_false (not_not.mpr e)]
    exact selected _ _ false (constant _ _)
  · rw [if_neg e,decide_eq_true e]
    exact selected _ _ true (constant _ _)

theorem correct (i : ℤ) (d : ℕ) (hd : d ≠ 0) :
    signed.Emits (decide (i < 0) :: pair (i.natAbs/d) (i.natAbs%d)) (integer (i / (d : ℤ))) := by
  by_cases e : i < 0
  · have eq : i / (d : ℤ) = -((i.natAbs / d : ℕ) : ℤ) -
        if i.natAbs % d = 0 then 0 else 1 := by
      conv => lhs; arg 1; rw [show i = -(i.natAbs : ℤ) by omega]
      rw [Int.neg_ediv,Int.sign_eq_one_of_pos (by omega)]
      simp only [Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero,Int.natCast_ediv]
    rw [eq,decide_eq_true e]
    exact selected _ _ true (subtracted (negated (peeked _ _)) (adjusted _ _))
  · have eq : ((i.natAbs / d : ℕ) : ℤ) = i / ↑d := by
      rw [Int.natCast_ediv,show (i.natAbs : ℤ) = i by omega]
    rw [← eq,decide_eq_false e]
    exact selected _ _ false (peeked _ _)

def down (a b : BitRoutine) :=
  (together (a.seq ChildRestore.flag)
    ((combine (a.seq absCode) b).seq RowDivide.divmod)).seq signed

theorem rounded (ha : a.Emits x (integer i)) (hb : b.Emits x (integer d)) (hd : 0 < d) :
    (down a b).Emits x (integer ⌊(i : ℚ) / d⌋) := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, d = (k : ℤ) := ⟨d.toNat,by omega⟩
  rw [Int.cast_natCast,Rat.floor_intCast_div_natCast]
  have hk : k ≠ 0 := by omega
  exact chain (concat (chain ha (RowFilter.sign_bit i))
    (chain (paired (chain ha (magnitude i)) hb) (RowDivide.result _ _ hk))) (correct i k hk)

end FlatnessBits.EndSigned
