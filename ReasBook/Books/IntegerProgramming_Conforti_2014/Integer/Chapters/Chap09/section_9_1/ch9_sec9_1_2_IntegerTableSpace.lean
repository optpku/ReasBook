/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableTick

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

open Forward (tape)
open QueueCount (marks)
open AxisProduct (packet)
open Polynomial AxisCost

def Fits (q : Polynomial ℕ) := ∀ {d : ℕ} (M : Shape d) (k : ℕ),
  rational_matrix_encoding_size (partialM M k) ≤ q.eval (rational_matrix_encoding_size M)

theorem fits : ∃ q, Fits q := by
  obtain ⟨q,hq⟩ := TableUniform.prefix_size
  exact ⟨q,fun M k => hq (fun i => M i) k⟩

def room {R : Type} [CommSemiring R] (l a : R) :=
  2*l+1 + (2*l+1 + (2*(7*l+2)+1 + (7*(a+l)+2)))

variable (D : Shape n) (x : Fin n → ℚ) {q : Polynomial ℕ} {l : ℕ}

theorem state_bound (hq : Fits q) (hs : rational_linear_system_encoding_size D x ≤ l)
    (j k : ℕ) (hk : j + k = n) :
    (tape j k D x (partialM D k)).length ≤ room l (q.eval l) := by
  have hn : n ≤ l := (vector_size_ge x).trans ((Nat.le_add_left _ _).trans hs)
  have ht : rational_linear_system_encoding_size (partialM D k) x ≤ q.eval l + l :=
    Nat.add_le_add ((hq D k).trans (evalMono q ((Nat.le_add_right _ _).trans hs)))
      ((Nat.le_add_left _ _).trans hs)
  have ha := shape_length D x
  have hb := shape_length (partialM D k) x
  simp only [tape,packet,List.length_append,SystemFrames.frame_length,marks,
    List.length_replicate,room]
  omega

attribute [local irreducible] tick
theorem path (hq : Fits q) (hs : rational_linear_system_encoding_size D x ≤ l)
    (j k : ℕ) (hk : j + k = n) :
    RowLoop.Path tick (room l (q.eval l)) j (tape j k D x (partialM D k))
      (tape 0 n D x (partialM D n)) := by
  induction j generalizing k with
  | zero =>
    rw [show k = n by omega]
    exact RowLoop.zero _ _ _
  | succ j ih =>
    let r : Fin n := ⟨k,by omega⟩
    have hm := RowLoop.one (tick_ok D x r j) (state_bound D x hq hs (j+1) k hk)
    simpa only [Nat.add_comm 1 j] using RowLoop.join hm (ih (k+1) (by omega))

end FlatnessBits.IntegerTable.Rows
