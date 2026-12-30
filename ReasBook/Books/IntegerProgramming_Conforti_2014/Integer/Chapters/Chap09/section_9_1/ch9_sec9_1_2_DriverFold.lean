/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverSelect

namespace FlatnessBits.Driver
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open BallSpace BallGain BallBox Central
open UpdateSize (numbering)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose RowArithmetic.mul RowArithmetic.sub
  RowDigit.add FieldOffset.cell FieldOffset.offset AxisVisit.each BallObjective.oracle
  UpdateCode.writeState

variable {m n : ℕ}

open FieldBranch (selected tagged branch)
attribute [local irreducible] DriverProduct.routine AxisInner.testRows TrialBits.le
  BallObjective.diagCode GaugeProduct.difference

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)


attribute [local irreducible] pickBody

variable (u v : Space n ℚ) (xs : List (Space n ℚ))
def potential := (pool A b u xs).length + (xs.flatMap item).length

theorem decrease : potential A b (Central.choose A b u v) xs ≤ potential A b u (v::xs) := by
  unfold Central.choose
  split <;> simp only [potential, pool, Central.input, packet, List.flatMap_cons,
    List.length_append, item, SystemFrames.frame_length] <;> omega

theorem pick_path {w : ℕ} (hp : potential A b u xs ≤ w) :
    let z := xs.foldl (Central.choose A b) u
    RowLoop.Path pickBody w xs.length (pool A b u xs) (pool A b z []) ∧
      (pool A b z []).length ≤ w := by
  induction xs generalizing u with
  | nil => exact ⟨RowLoop.zero _ _ _, (Nat.le_add_right _ _).trans hp⟩
  | cons x xs ih =>
    obtain ⟨h,p⟩ := ih _ ((decrease A b u x xs).trans hp)
    have hs := RowLoop.one (pick_next A b u x xs) ((Nat.le_add_right _ _).trans hp)
    rw [List.length_cons, Nat.add_comm xs.length 1, List.foldl_cons]
    exact ⟨RowLoop.join hs h,p⟩

def pick := RowLoop.machine pickBody

theorem pick_ok : pick.Emits (pool A b u xs)
    (Central.input A b (xs.foldl (Central.choose A b) u)) := by
  have hl : xs.length ≤ (xs.flatMap item).length := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, item, SystemFrames.frame_length, List.length_cons]
      omega
  have h : (xs.flatMap item).length ≤ (pool A b u xs).length := by
    rw [pool, List.length_append]
    exact Nat.le_add_left _ _
  have hw : potential A b u xs ≤ RowLoop.width (pool A b u xs).length := by
    unfold potential RowLoop.width
    omega
  obtain ⟨ht,he⟩ := pick_path A b u xs hw
  exact RowLoop.commit ht (by omega) he (pick_done _ _ _)

end FlatnessBits.Driver
