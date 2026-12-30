/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CutTransform

namespace FlatnessBits.CutFraction
open Binary BitRoutine RowArithmetic GraphJoin
attribute [local irreducible] EndSigned.down CutPair.gcd
variable {a b : BitRoutine} {s : Bits}

def normalize (a b : BitRoutine) :=
  together (EndSigned.down a (CutPair.gcd a b))
    ((EndSigned.down b (CutPair.gcd a b)).seq ChildRestore.strip)

theorem unsigned (k : ℕ) : ChildRestore.strip.Emits (integer k) (natural k) := by
  rw [integer,Int.natAbs_natCast]
  apply FieldBranch.selected
  cases decide ((k : ℤ) < 0) <;> exact MatrixCommit.copy_spec _

theorem reduced {x : ℤ} {d : ℕ} (ha : a.Emits s (integer x))
    (hb : b.Emits s (integer d)) (hd : d ≠ 0) :
    (normalize a b).Emits s (rational ((x : ℚ) / d)) := by
  have hg := CutPair.common ha hb
  rw [Int.gcd,Int.natAbs_natCast] at hg
  have hp : 0 < (Nat.gcd x.natAbs d : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)
  have e := Rat.divInt_eq_div x d
  rw [Rat.divInt_ofNat,Int.cast_natCast] at e
  rw [← e,rational,Rat.num_mkRat,Rat.den_mkRat,if_neg hd,if_neg hd,Nat.gcd_comm d]
  have h := CutPair.divided hb hg hp
  rw [← Int.natCast_ediv] at h
  exact concat (CutPair.divided ha hg hp) (chain h (unsigned _))

end FlatnessBits.CutFraction
