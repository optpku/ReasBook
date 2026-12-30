/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PathLeaf

/-! Reconstruct a positive-dimensional witness on the serialized pair
of bit strings used by the point return of PathCursor. Only the first
component is framed. The stored path may have an arbitrary suffix. -/
namespace FlatnessBits.PathReturn
open Binary Polynomial
variable {k n : ℕ}

def reader (k n : ℕ) : BitRoutine :=
  ⟨PathSlice.code k n,fun l ↦ 1+2*l,1+2*X,fun l ↦ by simp⟩

theorem read (p : LiftPath.Path k n) (tail : Bits) :
    (reader k n).Emits (ResidualPath.encode p ++ tail) (ResidualPath.encode p) := by
  refine ⟨_,run_mono (PathSlice.machine p tail) ?_⟩
  simp only [reader,List.length_append,ResidualPath.length]
  omega

def machine (k n : ℕ) :=
  FieldBranch.tag false ((BitRoutine.head false (reader k n)).seq (PathMachine.routine k n))

theorem emits (p : LiftPath.Path k n) (tail : Bits) (z : Fin k → ℤ) :
    (machine k n).Emits (frame (ResidualPath.encode p ++ tail) ++ vector z)
      (false :: vector (p.apply z)) := by
  have ha := BitRoutine.first false (vector z) (read p tail)
  exact FieldBranch.tagged false (BitRoutine.chain ha (PathMachine.emits p z))

theorem agrees (n : ℕ) (v : PathCursor.View) (bs : Bits)
    (h : PathSlice.Valid v.body.width n v.raw bs) :
    (machine v.body.width n).Emits (frame v.raw ++ bs) (PathCursor.point n v bs h).1 := by
  have aux : ∀ {d} (xs ys : Bits) (g : PathSlice.Valid d n xs ys),
      (machine d n).Emits (frame xs ++ ys)
        (RoutineRun.attach [false] (PathSlice.replay d n xs ys g).1).1 := by
    intro d xs ys g
    obtain ⟨p,tail,z,rfl,rfl⟩ := g
    obtain ⟨t,ht,_⟩ := PathSlice.certified p tail z ⟨p,tail,z,rfl,rfl⟩
    rw [ht,RoutineRun.attached]
    exact emits p tail z
  exact aux v.raw bs h

theorem certified (n : ℕ) :
    ∃ q : Polynomial ℕ, ∀ (v : PathCursor.View) (bs : Bits)
      (h : PathSlice.Valid v.body.width n v.raw bs),
      let xs := frame v.raw ++ bs
      let ys := (PathCursor.point n v bs h).1
      ∃ t, IndexedCode.compute (machine v.body.width n) xs = some (ys, t) ∧
        ys.length < t ∧ t ≤ q.eval xs.length := by
  obtain ⟨q,hq⟩ := PathMachine.uniform (fun d ↦ machine d n) n
  refine ⟨q,fun v bs h ↦ ?_⟩
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured (agrees n v bs h)
  obtain ⟨p,_,_,_,_⟩ := h
  exact ⟨t,ht,hl,hb.trans (hq _ p.dimension _)⟩

end FlatnessBits.PathReturn
