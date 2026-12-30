/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableExecution

namespace FlatnessBits.IntegerTable.Rows
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open Conforti96.RationalOrthogonal
open AxisProduct (skip)
open VertexTuples (blocks)
open MatrixCommit (copyBits copy_spec)
open GraphJoin (concat together)
open DescentPacket (framed wrap)
open WordUnimodularInverse (cast)
open Forward.Elim (square square_ok convertShape convert_ok)
attribute [local irreducible] AxisVisit.table AxisPair.fetch AxisState.center
  FieldOffset.cell GaugeCheck.cast Forward.Elim.square Forward.Elim.convertShape
variable {n : ℕ}


attribute [local irreducible] here AxisFold.dot UpdateCode.totalDiv
def omitHead (f : BitRoutine) := FieldOps.drop.seq f
def get (src f g : BitRoutine) := (ask f g src).seq cell
def dotCode (src f dst g : BitRoutine) := AxisFold.dot (src.seq InputAxis.height)
  (get (omitHead src) (omitHead f) here) (get (omitHead dst) (omitHead g) here)
def ratioCode (src f dst g : BitRoutine) :=
  UpdateCode.totalDiv (dotCode src f dst g) (dotCode dst g dst g)

variable {s : Bits} {src dst f g : BitRoutine}
variable {M T : Shape n} {a b : Fin n → ℚ} {i j : Fin n}

theorem omit_ok {y : Bits} (k : ℕ) (hf : f.Emits s y) :
    (omitHead f).Emits (natural k ++ s) y := chain (skip _ _) hf

theorem get_ok (hs : src.Emits s (system M a)) (hf : f.Emits s (natural i.val))
    (hg : g.Emits s (natural j.val)) :
    (get src f g).Emits s (rational (M i j)) :=
  chain (concat hg (concat hf hs)) (SystemOffsets.matrix M a i j)

attribute [local irreducible] get
theorem dot_ok (hs : src.Emits s (system M a)) (hf : f.Emits s (natural i.val))
    (ht : dst.Emits s (system T b)) (hg : g.Emits s (natural j.val)) :
    (dotCode src f dst g).Emits s (rational (M i ⬝ᵥ T j)) :=
  AxisFold.evaluated (chain hs (InputAxis.rows M a)) (M i) (T j)
    (fun k => get_ok (i := i) (j := k) (omit_ok _ hs) (omit_ok _ hf) (here_ok _ _))
    (fun k => get_ok (i := j) (j := k) (omit_ok _ ht) (omit_ok _ hg) (here_ok _ _))

attribute [local irreducible] dotCode
theorem ratio_ok (hs : src.Emits s (system M a)) (hf : f.Emits s (natural i.val))
    (ht : dst.Emits s (system T b)) (hg : g.Emits s (natural j.val)) :
    (ratioCode src f dst g).Emits s (rational (ratio (M i) (T j))) :=
  UpdateCode.quotient (dot_ok (i := i) (j := j) hs hf ht hg) (dot_ok (i := j) (j := j) ht hg ht hg)

end FlatnessBits.IntegerTable.Rows
