/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutCoefficients

namespace FlatnessBits.CutPair
open Binary BitRoutine GraphJoin RowArithmetic CutCoefficients
open FieldBranch (selected branch)
open MatrixCommit (copy_spec copyBits)
attribute [local irreducible] left right EndSigned.down EndSigned.neg RowEuclid.routine
variable {u v : BitRoutine} {s : Bits} {x y : ℤ}

def gcd (u v : BitRoutine) :=
  (RowDigit.combine (u.seq EndSigned.absCode) (v.seq EndSigned.absCode)).seq RowEuclid.routine

theorem common (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y)) :
    (gcd u v).Emits s (integer (Int.gcd x y)) :=
  chain (RowDigit.paired (chain hu (EndSigned.magnitude _)) (chain hv (EndSigned.magnitude _)))
    (RowEuclid.gcd _ _)

theorem divided (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y)) (hy : 0 < y) :
    (EndSigned.down u v).Emits s (integer (x / y)) := by
  have h := EndSigned.rounded hu hv hy
  rw [Int.floor_div_cast_of_nonneg hy.le,Int.floor_intCast] at h
  exact h

def nonzero (u v : BitRoutine) : Fin 2 → Fin 2 → BitRoutine :=
  ![![left u v,EndSigned.neg (EndSigned.down v (gcd u v))],
    ![right u v,EndSigned.down u (gcd u v)]]

theorem cases_ok (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y))
    (h : ¬ (x = 0 ∧ y = 0)) (i j : Fin 2) :
    (nonzero u v i j).Emits s (integer (NormalForm.pair x y i j)) := by
  have hg : 0 < (Int.gcd x y : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Int.gcd_eq_zero_iff.mp h)
  have e := common hu hv
  rw [NormalForm.pair,if_neg h]
  fin_cases i <;> fin_cases j
  · exact coeffA hu hv
  · exact EndSigned.negated (divided hv e hg)
  · exact coeffB hu hv
  · exact divided hu e hg

def cell (u v : BitRoutine) (i j : Fin 2) :=
  (together ((gcd u v).seq VectorNonzero.routine) copyBits).seq
    (branch (constInt ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j)) (nonzero u v i j))

theorem computed (hu : u.Emits s (integer x)) (hv : v.Emits s (integer y)) (i j : Fin 2) :
    (cell u v i j).Emits s (integer (NormalForm.pair x y i j)) := by
  have he := chain (common hu hv) (RowFilter.not_zero _)
  simp only [ne_eq,Int.natCast_eq_zero,Int.gcd_eq_zero_iff] at he
  refine chain (concat he (copy_spec _)) ?_
  by_cases h : x = 0 ∧ y = 0
  · rw [decide_eq_false (not_not.mpr h),NormalForm.pair,if_pos h]
    exact selected _ _ false (constant _ _)
  · rw [decide_eq_true h]
    exact selected _ _ true (cases_ok hu hv h i j)

end FlatnessBits.CutPair
