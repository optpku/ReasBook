/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DriverLoop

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

attribute [local irreducible] loop
open Polynomial FlatnessSupport UpdateSize
open Rounded (places path pointWidth widthPoly width_eval)
open UpdateCode (packetCap)
attribute [local irreducible] body candidate

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def roundsNeeded := count n (inputBits A b)
def seed := initial (Index n) (radiusBits n (inputBits A b))
def start := tape (depth A b) (roundsNeeded A b) [] A b (seed A b)
def output := (Rounded.points A b (inputBits A b)).flatMap item

theorem view_bound (S : State (Index n)) {k : ℕ} (hk : dim n ≤ k) (hs : Fits S k) :
    (view A b S).length ≤ 2 * (system A b).length + 1 + packetCap k := by
  rw [view, List.length_append, SystemFrames.frame_length]
  apply Nat.add_le_add_left
  have he := UpdateCode.local_size (numbering n) S S.2 hk hs hs.2
  change (frame (base S) ++ base S).length ≤ _ at he
  rw [List.length_append] at he
  exact (Nat.le_add_left _ _).trans he

theorem lower_bounds :
    (system A b).length ≤ (start A b).length ∧ roundsNeeded A b ≤ (start A b).length ∧
    places (dim n) (depth A b) ≤ (start A b).length := by
  simp only [start, tape, focus, view, List.length_append, SystemFrames.frame_length,
    marks, List.length_replicate]
  omega

theorem all_views (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∀ T ∈ states (depth A b) (normalAt A b) (roundsNeeded A b + 1) (seed A b),
      (view A b T).length ≤ capacity (start A b).length := by
  intro T ht
  have hs := (lower_bounds A b).1
  have hw := (Rounded.width_uniform A b hc).trans
    (evalMono widthPoly ((size_bounds A b).1.trans hs))
  rw [width_eval] at hw
  have h := history_bound (depth A b) (normalAt A b) (roundsNeeded A b + 1)
    (radiusBits n (inputBits A b)) _ (Rounded.init_bound _) (init_fits _ _) _ ht
  rw [dimension] at h
  let k := 2 * pointWidth (start A b).length
    (precision (start A b).length (start A b).length (start A b).length) + 4
  have hh : dim n ≤ k ∧ Fits T k := by
    refine ⟨?_,enlarge h ?_⟩ <;>
      simp only [k,pointWidth,Rounded.width,radiusBits] at * <;>
      simp only [depth, roundsNeeded, Nat.succ_mul] at * <;> omega
  apply (view_bound A b T hh.1 hh.2).trans
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) _) _

theorem loop_start (hc : IsCompact (rational_matrix_polyhedron A b)) :
    loop.Emits (start A b) (output A b) := by
  obtain ⟨_,hj,hp⟩ := lower_bounds A b
  have h := loop_ok (depth A b) (roundsNeeded A b) [] A b (seed A b) hj hp
    (all_views A b hc) (by rw [List.length_nil, zero_add]; exact Nat.mul_le_mul_right _ hj)
  rw [List.nil_append] at h
  exact h

end FlatnessBits.Driver
