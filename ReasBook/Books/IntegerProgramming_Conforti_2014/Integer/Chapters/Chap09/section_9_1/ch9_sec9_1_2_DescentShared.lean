/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentWriter

namespace FlatnessBits.DescentShared
open DescentJobs DescentSplice BranchSearch LayerSlices Binary Polynomial
open LayerBatch (record mass expected)
variable {m n : ℕ}
open DescentWriter
open PortBatch (Pair pack)

def share (p : Bits) : List Pair → Bits
  | [] => frame []
  | x::xs => frame p ++ pack (x::xs)

theorem output (p : Bits) (xs : List Pair) (i : ℕ) (h : xs.length ≤ i) :
    (loop i).Emits (share p xs) (put p xs) ∧
      (share p xs).length ≤ 2*(put p xs).length+1 := by
  cases xs with
  | nil => exact ⟨empty [] i,le_rfl⟩
  | cons x xs =>
    refine ⟨fill p _ i h,?_⟩
    have hv := volume p (x::xs)
    rw [share,List.length_append,SystemFrames.frame_length]
    have hl : 2*p.length ≤ (put p (x::xs)).length := by
      simp only [put,List.flatMap_cons,List.length_append,SystemFrames.frame_length]
      omega
    omega

def pair (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (j : ℤ) : Pair :=
  (vector (c.origin j),system (c.childA A) (c.childb A b j))

def raw (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (d : Fin (n+1) → ℤ) :=
  match Projection.extrema A b d with
  | none => frame []
  | some (l,u) =>
    let c := makeCut d l u
    share (ResidualPath.rows c.D) ((allowed c c.levels).map (pair c A b))

def machine (n : ℕ) := loop (LayerLimit.branches (n+1)+1)

theorem ready (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin (n+1) → ℤ) (hd : DescentControl.Eligible A b d) :
    (machine n).Emits (raw A b d) (jobs A b d) ∧
      (raw A b d).length ≤ 2*(jobs A b d).length+1 := by
  unfold raw jobs
  cases he : Projection.extrema A b d with
  | none => exact ⟨empty [] _,le_rfl⟩
  | some lu =>
    obtain ⟨l,u⟩ := lu
    let c := makeCut d l u
    have hl : ((allowed c c.levels).map (pair c A b)).length ≤ LayerLimit.branches (n+1)+1 := by
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans ((DescentVolume.count A b hc d hd he).trans
        (Nat.add_le_add_right (LayerLimit.majorant n) 1))
    have hv := output (ResidualPath.rows c.D) _ _ hl
    rw [put,List.flatMap_map] at hv
    exact hv

end FlatnessBits.DescentShared
