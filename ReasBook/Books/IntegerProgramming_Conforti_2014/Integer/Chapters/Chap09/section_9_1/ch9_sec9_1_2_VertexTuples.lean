/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexDeterminant
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalGrid

namespace FlatnessBits.VertexTuples
open Binary GraphJoin BitRoutine RowProduct
open DescentPacket (wrap framed)
open VertexTest (tuples)
variable {α : Type} {m n : ℕ}

def blocks (v : Fin n → Bits) := (List.ofFn v).flatMap frame

theorem front (a : α → Bits) (i : α) (r : Fin n → α) :
    blocks (a ∘ (Fin.cons i r : Fin (n + 1) → α)) = frame (a i) ++ blocks (a ∘ r) := by
  simp [blocks,List.ofFn_succ,Function.comp_def,Fin.cons_succ]

theorem lookup (v : Fin n → Bits) (i : Fin n) :
    (RowCombine.atField i).Emits (blocks v) (v i) :=
  chain (AttachWord.emits _ _) (RowAccess.select i v)

def routine : ℕ → BitRoutine
  | 0 => FieldBranch.tag false erase
  | k + 1 => (together ((routine k).seq (mark.seq (wrap false))) mark).seq (cross (wrap false))

theorem all (a : Fin m → Bits) (k : ℕ) :
    (routine k).Emits (items a (List.finRange m))
      (items (fun r => blocks (a ∘ r)) (tuples m k)) := by
  induction k with
  | zero =>
    have h : erase.Emits (items a (List.finRange m)) [] := ⟨1,rfl⟩
    simpa [routine,tuples,items,blocks,frame] using FieldBranch.tagged false h
  | succ k ih =>
    rw [routine]
    refine chain (concat (chain ih (chain (packed _ _) (framed _))) (packed _ _)) ?_
    have e := crossed a (fun r => blocks (a ∘ r)) (List.finRange m) (tuples m k)
      (fun i r => frame (frame (a i) ++ blocks (a ∘ r))) (f := wrap false) (fun _ _ => framed _)
    simpa only [tuples,items,List.flatMap_map,Function.comp_apply,front] using e

theorem vectors (a : α → Bits) (xs : List α) (k : ℕ) :
    (routine k).Emits (items a xs)
      (items (fun r => blocks (a ∘ r)) (RationalGrid.vectors xs k)) := by
  have h := all (a ∘ xs.get) k
  have he : items (a ∘ xs.get) (List.finRange xs.length) = items a xs := by
    have e : (List.finRange xs.length).map xs.get = xs := by
      rw [← List.ofFn_eq_map,List.ofFn_get]
    simpa only [items,List.flatMap_map,Function.comp_assoc] using congrArg (items a) e
  rw [he] at h
  simpa only [RationalGrid.vectors,items,List.flatMap_map,Function.comp_def] using h

end FlatnessBits.VertexTuples
