/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableDot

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

variable {s : Bits} {src dst f g : BitRoutine}
variable {M T : Shape n} {a b : Fin n → ℚ} {i j : Fin n}

attribute [local irreducible] get ratioCode AxisFold.dot GaugeProduct.difference

def component (src f dst g : BitRoutine) :=
  GaugeProduct.difference (get src f g) (AxisFold.dot (src.seq InputAxis.height)
    (ratioCode (omitHead src) (omitHead f) (omitHead dst) here)
    (get (omitHead dst) here (omitHead g)))

theorem component_ok (hs : src.Emits s (system M a)) (hf : f.Emits s (natural i.val))
    (ht : dst.Emits s (system T b)) (hg : g.Emits s (natural j.val)) :
    (component src f dst g).Emits s
      (rational (M i j - ((fun k => ratio (M i) (T k)) ⬝ᵥ (fun k => T k j)))) :=
  GaugeProduct.minus (get_ok (i := i) (j := j) hs hf hg)
    (AxisFold.evaluated (chain hs (InputAxis.rows M a))
      (fun k => ratio (M i) (T k)) (fun k => T k j)
      (fun k => ratio_ok (i := i) (j := k) (omit_ok _ hs) (omit_ok _ hf)
        (omit_ok _ ht) (here_ok _ _))
      (fun k => get_ok (i := k) (j := j) (omit_ok _ ht) (here_ok _ _) (omit_ok _ hg)))

def partialM (D : Shape n) (k : ℕ) : Shape n := Matrix.of (table (fun i => D i) k)

theorem entry (D : Shape n) (r c : Fin n) :
    residual (D r) (table (fun i => D i) r.val) r c =
      D r c - ((fun k => ratio (D r) (partialM D r.val k)) ⬝ᵥ fun k => partialM D r.val k c) := by
  simp only [Conforti96.RationalOrthogonal.residual, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  apply congrArg (fun z : ℚ => D r c - z)
  apply Finset.sum_subset (Finset.subset_univ (Finset.Iio r))
  intro k _ h
  have hk : r.val ≤ k.val := Fin.le_def.mp (le_of_not_gt (fun h' => h (Finset.mem_Iio.mpr h')))
  have hz : table (fun i => D i) r.val k = 0 := TableUniform.untouched (fun i => D i) _ _ hk
  simp [hz]

theorem next_entry (D : Shape n) (r u v : Fin n) :
    partialM D (r.val + 1) u v =
      if u = r then residual (D r) (table (fun i => D i) r.val) r v
      else partialM D r.val u v := by
  rw [partialM, Matrix.of_apply, table]
  dsimp only
  rw [dif_pos r.isLt]
  by_cases hu : u = r
  · subst u
    simp
  · rw [if_neg hu, Function.update_of_ne hu]
    rfl

end FlatnessBits.IntegerTable.Rows
