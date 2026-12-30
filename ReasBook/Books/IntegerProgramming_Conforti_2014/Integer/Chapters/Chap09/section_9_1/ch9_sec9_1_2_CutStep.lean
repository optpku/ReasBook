/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelAssembly
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PairWords

namespace FlatnessBits.CutStep
open Binary BitRoutine GraphJoin RowArithmetic ScaledInequality RowCombine
open FieldBranch (branch tag selected tagged)
open MatrixCommit (copyBits copy_spec)
open DescentPacket (framed wrap)
attribute [local irreducible] RowDivide.rem RowDivide.quot mul sub atField

def row (a b : ℕ) (x y z v : ℤ) : Fin 6 → ℤ := ![a,b,x,y,z,v]
def state (a b : ℕ) (x y z v : ℤ) := fields (row a b x y z v)
def answer (z v : ℤ) := frame (integer z) ++ integer v
def read (i : Fin 6) := atField i
def args := RowDigit.combine (read 1) (read 0)
def update (i j : Fin 6) := sub (read j) (mul (args.seq RowDivide.quot) (read i))
def next : Fin 6 → BitRoutine :=
  ![args.seq RowDivide.rem,read 0,update 2 4,update 3 5,read 2,read 3]
def advance := gather (fun i => (next i).seq (wrap false)) (List.finRange 6)
def endCode := RowDigit.combine (read 4) (read 5)
def body := (together ((read 0).seq VectorNonzero.routine) copyBits).seq
  (branch (tag false endCode) (tag true advance))

variable (a b : ℕ) (x y z v : ℤ)

theorem test : (together ((read 0).seq VectorNonzero.routine) copyBits).Emits
    (state a b x y z v) (decide (a ≠ 0) :: state a b x y z v) := by
  have h := RowFilter.not_zero (a : ℤ)
  simp only [ne_eq,Int.natCast_eq_zero] at h
  exact concat (chain (got (row a b x y z v) 0) h) (copy_spec _)

theorem stop : body.Emits (state 0 b x y z v) (false :: answer z v) :=
  chain (test 0 b x y z v) (selected _ _ false (tagged false
    (concat (chain (got (row 0 b x y z v) 4) (framed _)) (got (row 0 b x y z v) 5))))

def afterRow := row (b%a) a (z - (↑(b/a) : ℤ)*x) (v - (↑(b/a) : ℤ)*y) x y

theorem cell (ha : a ≠ 0) (i : Fin 6) :
    (next i).Emits (state a b x y z v) (integer (afterRow a b x y z v i)) := by
  have r := got (row a b x y z v)
  have arg : args.Emits (state a b x y z v) (RowDigit.pair b a) :=
    RowDigit.paired (r 1) (r 0)
  have q := chain arg (RowDivide.quotient b a ha)
  fin_cases i
  · exact chain arg (RowDivide.remainder b a ha)
  · exact r 0
  · exact subtracted (r 4) (multiplied q (r 2))
  · exact subtracted (r 5) (multiplied q (r 3))
  · exact r 2
  · exact r 3

theorem step (ha : a ≠ 0) :
    body.Emits (state a b x y z v) (true :: fields (afterRow a b x y z v)) := by
  have e := test a b x y z v
  rw [decide_eq_true ha] at e
  refine chain e (selected _ _ true (tagged true ?_))
  rw [fields,List.ofFn_eq_map,List.flatMap_map]
  exact gathered _ _ _ (fun i => chain (cell a b x y z v ha i) (framed _))

end FlatnessBits.CutStep
