/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassOuter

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


attribute [local irreducible] outer control start
variable {p q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

theorem outer_path (hp : Enough p) (hq : Rows.Fits q) (hv : IsUnit V.det)
    {w : ℕ} (hw : ∀ m ≤ n, (outerState B V x m).length ≤ w) (m : ℕ) (hm : m ≤ n) :
    RowLoop.Path (control (outer p q)) w m (tape n 0 S) (outerState B V x m) := by
  induction m with
  | zero => exact RowLoop.zero _ _ _
  | succ m ih =>
    exact RowLoop.join (ih (by omega))
      (RowLoop.one (outer_step B V x hp hq hv m hm) (hw m (by omega)))

def allColumns (p q : Polynomial ℕ) := start.seq (runLoop p (control (outer p q)))

theorem sweep_ok (hp : Enough p) (hq : Rows.Fits q) (hv : IsUnit V.det) :
    (allColumns p q).Emits S (state (sweep B V n) B.basisMatrix x) := by
  let l := (tape n 0 S).length
  have hs : (S).length ≤ l := by unfold l; rw [tape_len]; omega
  have hn : n ≤ l := by unfold l; rw [tape_len]; omega
  obtain ⟨b,hb,hw⟩ := hp B V x hv l hs
  have ht (m : ℕ) (hm : m ≤ n) :
      (outerState B V x m).length ≤ p.eval l :=
    hw _ (hb.1 m hm) _ _ (by omega) hm
  refine chain (start_ok B V x) (loop_ok (p := p)
    (outer_path B V x hp hq hv ht n le_rfl) hn (ht _ le_rfl) ?_)
  rw [outerState,Nat.sub_self]
  exact stop _ _ _

end FlatnessBits.IntegerTable.Passes
