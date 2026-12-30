/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassInner

namespace FlatnessBits.IntegerTable.Passes
open scoped Matrix
open Conforti96 RationalSweep RationalAdjacent RationalOrthogonal
open Polynomial AxisCost RestoreSize
open Binary BitRoutine FieldOps
open SharpState (state)
open QueueCount (marks)
open RowDigit (combine)
open GraphJoin (together concat)
open DescentPacket (framed)
open FieldBranch (branch tagged selected)
open MatrixCommit (copyBits copy_spec)
open Forward (dec_ok)
open Columns
variable {n : ℕ}


open SweepWidth (Ready)
attribute [local irreducible] Passes.inner control
variable {p q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

def substate (j : Fin n) (m : ℕ) :=
  tape (j.val - m) j.val (state (column B V j m) B.basisMatrix x)

theorem column_path (hq : Rows.Fits q) (j : Fin n) {w : ℕ}
    (hw : ∀ m ≤ j.val, (substate B V x j m).length ≤ w) (m : ℕ) (hm : m ≤ j.val) :
    RowLoop.Path (control (Passes.inner q)) w m (tape j.val j.val S) (substate B V x j m) := by
  induction m with
  | zero => exact RowLoop.zero _ _ _
  | succ m ih =>
    let k : Fin n := ⟨j.val - (m + 1), by omega⟩
    have ht : (control (Passes.inner q)).Emits (substate B V x j m)
        (true :: substate B V x j (m + 1)) := by
      have he : j.val - m = k.val + 1 := by dsimp [k]; omega
      unfold substate
      rw [he, column]
      rw [dif_pos (show m < j.val from hm)]
      exact inner_step B _ x hq j k
    exact RowLoop.join (ih (by omega)) (RowLoop.one ht (hw m (by omega)))

def reduceOne (p q : Polynomial ℕ) := runLoop p (control (Passes.inner q))

theorem column_ok (hp : Enough p) (hq : Rows.Fits q) (hv : IsUnit V.det)
    (j : Fin n) (hr : Ready B V j) :
    (reduceOne p q).Emits (tape j.val j.val S)
      (state (column B V j j.val) B.basisMatrix x) := by
  let l := (tape j.val j.val S).length
  have hs : (S).length ≤ l := by unfold l; rw [tape_len]; omega
  have hj : j.val ≤ l := by unfold l; rw [tape_len]; omega
  obtain ⟨b,hb,hw⟩ := hp B V x hv l hs
  have ht (m : ℕ) (hm : m ≤ j.val) :
      (substate B V x j m).length ≤ p.eval l :=
    hw _ (hb.2 j hr m hm) _ _ (by omega) j.isLt.le
  refine loop_ok (p := p) (column_path B V x hq j ht j.val le_rfl) hj (ht _ le_rfl) ?_
  rw [substate,Nat.sub_self]
  exact stop _ _ _

end FlatnessBits.IntegerTable.Passes
