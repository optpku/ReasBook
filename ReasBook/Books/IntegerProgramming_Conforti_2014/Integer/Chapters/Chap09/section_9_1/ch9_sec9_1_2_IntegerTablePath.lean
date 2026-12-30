/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableSubtract

namespace FlatnessBits.IntegerTable
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open AxisVisit (table table_spec)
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

open Polynomial AxisCost Conforti96 RationalAdjacent PrintedHistory PrintedTermination
open PrintedTransition (nextWord)
attribute [local irreducible] beginTable answer changed
variable (B : RationalBasis n) (a : Fin n → ℚ)

def before (k : ℕ) := state (atRound B 1 k) B.basisMatrix a
def after (k : ℕ) := nextWord B a (tested B 1 k) (pick B (tested B 1 k))

/-- Only the states reached before the first stop are used. -/
def Performs (g : BitRoutine) :=
  ∀ k < index B, g.Emits (before B a k) (after B a k)

theorem on_history : Performs B a (PrintedTransition.body n) := by
  intro k _
  exact PrintedTransition.step B a (atRound B 1 k)

theorem continuing {k : ℕ} (hk : k + 1 < index B) :
    after B a k = true :: before B a (k + 1) := by
  have h := (first_stop B (PrintedRun.limit B) 1 (terminal B)).2.1 k (by omega)
  rw [after,before,PrintedStateSize.reached]
  cases he : pick B (tested B 1 k) with
  | none => exact False.elim (h he)
  | some i => rfl

theorem stopping :
    after B a (index B - 1) = false :: state (matrixAt B (index B)) B.basisMatrix a := by
  obtain ⟨hp,_,ht⟩ := first_stop B (PrintedRun.limit B) 1 (terminal B)
  rw [after,ht _ le_rfl,hp,nextWord]

theorem prefix_path {g : BitRoutine} (hg : Performs B a g) {w : ℕ}
    (hw : ∀ k < index B, (before B a k).length ≤ w) (k : ℕ) (hk : k < index B) :
    RowLoop.Path g w k (before B a 0) (before B a k) := by
  induction k with
  | zero => exact RowLoop.zero _ _ _
  | succ k ih =>
    have h := hg k (by omega)
    rw [continuing B a hk] at h
    exact RowLoop.join (ih (by omega)) (RowLoop.one h (hw k (by omega)))

theorem trace {g : BitRoutine} (hg : Performs B a g) {w : ℕ}
    (hw : ∀ k < index B, (before B a k).length ≤ w) :
    ∃ t, Iterate.Trace g.code (state 1 B.basisMatrix a)
        (state (matrixAt B (index B)) B.basisMatrix a) t ∧ t ≤ index B * g.fuel w := by
  have hp := PrintedTermination.positive B
  have hk : index B - 1 < index B := by omega
  have h := hg _ hk
  rw [stopping] at h
  obtain ⟨t,he,hb⟩ := RowLoop.price h (hw _ hk)
  obtain ⟨u,hu,hc⟩ := prefix_path B a hg hw _ hk (.last he)
  refine ⟨u,hu,hc.trans ?_⟩
  have hz := Nat.add_le_add_left hb ((index B - 1) * g.fuel w)
  simpa only [← Nat.succ_mul, Nat.sub_add_cancel hp] using hz

end FlatnessBits.IntegerTable
