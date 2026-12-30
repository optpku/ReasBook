/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedCoefficient

namespace FlatnessBits.PrintedSweepCode
open Binary BitRoutine RowArithmetic Conforti96 RationalOrthogonal RationalSweep
attribute [local irreducible] PrintedCoefficient.read LineNearest.nearest CutMatrix.product
variable {n : ℕ} {s : Bits}

def elementary (j k : Fin n) (f : BitRoutine) : CutMatrix.Code n :=
  fun i l => RowDigit.add (constInt ((1 : Change n) i l))
    (if k = i ∧ j = l then EndSigned.neg (f.seq LineNearest.nearest) else constInt 0)

theorem elementary_ok (j k : Fin n) {x : ℚ} {f : BitRoutine}
    (h : f.Emits s (rational x)) :
    CutMatrix.Produces (elementary j k f) s (Matrix.transvection k j (-round x)) := by
  intro i l
  rw [Matrix.transvection, Matrix.add_apply, Matrix.single_apply]
  apply RowDigit.sum (constant _ _)
  split
  · exact EndSigned.negated (chain h (LineNearest.evaluated _))
  · exact constant _ _

variable (D : VertexDeterminant.Table n)

def update (u : CutMatrix.Code n) (j k : Fin n) :=
  CutMatrix.product u (elementary j k (PrintedCoefficient.read D u j k))

def visit (u : CutMatrix.Code n) (j : Fin n) : ℕ → CutMatrix.Code n
  | 0 => u
  | m + 1 =>
    let v := visit u j m
    if h : m < j.val then update D v j ⟨j.val - (m + 1),by omega⟩ else v

def all (u : CutMatrix.Code n) : ℕ → CutMatrix.Code n
  | 0 => u
  | m + 1 =>
    let v := all u m
    if h : m < n then visit D v ⟨m,h⟩ m else v

variable (B : RationalBasis n) (hd : VertexDeterminant.Reads D s B.basisMatrix)
  {u : CutMatrix.Code n} {U : Change n} (hu : CutMatrix.Produces u s U)
include hd hu

theorem updated (j k : Fin n) :
    CutMatrix.Produces (update D u j k) s (shear B U j k) :=
  CutMatrix.product_ok hu (elementary_ok j k (PrintedCoefficient.emitted D u B U hd hu j k))

theorem visited (j : Fin n) (m : ℕ) :
    CutMatrix.Produces (visit D u j m) s (column B U j m) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    rw [visit,column]
    split
    · exact updated D B hd ih _ _
    · exact ih

theorem computed (m : ℕ) : CutMatrix.Produces (all D u m) s (sweep B U m) := by
  induction m with
  | zero => exact hu
  | succ m ih =>
    rw [all,sweep]
    split
    · exact visited D B hd ih _ _
    · exact ih

end FlatnessBits.PrintedSweepCode
