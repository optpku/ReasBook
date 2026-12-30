/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassScanStep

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

open PrintedRun (interchange)
open PrintedTransition (nextWord)
open FieldOffset (query)
variable {q : Polynomial ℕ}
variable (B : RationalBasis n) (V : Change n) (x : Fin n → ℚ)
local notation "S" => state V B.basisMatrix x

attribute [local irreducible] scanStep
def remaining (k : ℕ) := scan B V ((List.finRange (n - 1)).drop k)

theorem done : remaining B V (n - 1) = none := by
  rw [remaining,List.drop_eq_nil_of_le (by simp),scan]

theorem current (k : ℕ) (hk : k < n - 1) :
    remaining B V k = if bad B V ⟨k,hk⟩ then some ⟨k,hk⟩ else remaining B V (k + 1) := by
  have h : k < (List.finRange (n - 1)).length := by simpa
  have hi : (List.finRange (n - 1))[k]'h = ⟨k,hk⟩ := by
    rw [List.getElem_finRange]
    apply Fin.ext
    rfl
  unfold remaining
  rw [List.drop_eq_getElem_cons h,hi,scan]

/-- Keep the first hit, with its exact tape. Later indices are not executed. -/
theorem scan_path (hq : Rows.Fits q) (r k : ℕ) (hk : r + k = n - 1) :
    ∃ t ≤ r, ∃ y, RowLoop.Path (scanStep q) (tape (n - 1) 0 S).length t
        (tape r k S) y ∧ y.length ≤ (tape (n - 1) 0 S).length ∧
      (scanStep q).Emits y (false :: nextWord B x V (remaining B V k)) := by
  have hw : (tape r k S).length ≤ (tape (n - 1) 0 S).length := by
    rw [tape_len,tape_len]; omega
  induction r generalizing k with
  | zero =>
    refine ⟨0,le_rfl,_,RowLoop.zero _ _ _,hw,?_⟩
    rw [show k = n - 1 by omega,done]
    exact end_ok _ _ _ _ _
  | succ r ih =>
    have hl : k < n - 1 := by omega
    let i : Fin (n - 1) := ⟨k,hl⟩
    have h := visit_ok B V x hq r i
    rw [current B V k hl]
    by_cases he : bad B V i = true
    · rw [if_pos he] at h ⊢
      exact ⟨0,Nat.zero_le _,_,RowLoop.zero _ _ _,hw,h⟩
    · rw [if_neg he] at h ⊢
      obtain ⟨t,ht,y,hy,hw',hz⟩ := ih (k + 1) (by omega) (by rw [tape_len,tape_len]; omega)
      exact ⟨1 + t,by omega,y,RowLoop.join (RowLoop.one h hw) hy,hw',hz⟩

end FlatnessBits.IntegerTable.Passes
