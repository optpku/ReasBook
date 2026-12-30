/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortSuffix
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GraphJoin
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FiniteShear

namespace FlatnessBits.PortIndex
open PathSlice Polynomial FieldBranch
variable {k d : ℕ}

theorem decreasing {a b : ℕ} (h : a < b) (hb : b ≤ k) : count b k < count a k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have ha : a ≠ k+1 := by omega
    simp only [count, if_neg ha]
    split
    · omega
    · have := ih (by omega)
      omega

/-- This lookup only runs while generating the fixed program. -/
def dim (k i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if count (j+1) k = i then j+1 else dim k i j

theorem inverse {j : ℕ} (hd : d ≤ j) (hj : j ≤ k) : dim k (count d k) j = d := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero hd).symm
  | succ j ih =>
    rw [dim]
    rcases Nat.eq_or_lt_of_le hd with h|h
    · rw [h, if_pos rfl]
    · rw [if_neg (ne_of_lt (decreasing h hj)), ih (by omega) (by omega)]

def path (d k : ℕ) : BitRoutine where
  code := PathSlice.code d k
  fuel := fun n => 2*n+1
  polynomial := ⟨2*X+1, by intro n; simp⟩

theorem extract (p : LiftPath.Path d k) (xs : Bits) :
    (path d k).Emits (ResidualPath.encode p ++ xs) (ResidualPath.encode p) := by
  refine ⟨_,run_mono (PathSlice.machine p xs) ?_⟩
  simp only [path,List.length_append,ResidualPath.length]
  omega

def taggedDim (m : BitRoutine) : ℕ → BitRoutine
  | 0 => tag false m
  | i+1 => tag true (taggedDim m i)

theorem write {m : BitRoutine} {xs ys : Bits} (h : m.Emits xs ys) (i : ℕ) :
    (taggedDim m i).Emits xs (List.replicate i true ++ false :: ys) := by
  induction i with
  | zero => exact tagged false h
  | succ i ih =>
    rw [taggedDim,List.replicate_succ,List.cons_append]
    exact tagged true ih

def line (k i : ℕ) := taggedDim (path (dim k i k) k) (dim k i k)

def table (k i : ℕ) : ℕ → BitRoutine
  | 0 => branch (line k i) GraphJoin.erase
  | f+1 => branch (line k i) (table k (i+1) f)

def header (p : LiftPath.Path d k) := List.replicate d true ++ false :: ResidualPath.encode p

theorem row (p : LiftPath.Path d k) (xs : Bits) (i f j : ℕ)
    (he : i+j = count d k) (hb : j ≤ f) :
    (table k i f).Emits (List.replicate j true ++ false :: (ResidualPath.encode p ++ xs))
      (header p) := by
  induction j generalizing i f with
  | zero =>
    simp only [Nat.add_zero] at he
    subst i
    have hh : (line k (count d k)).Emits (ResidualPath.encode p ++ xs) (header p) := by
      rw [line,inverse p.dimension le_rfl]
      exact write (extract p xs) _
    cases f <;> rw [table] <;> exact selected _ _ false hh
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [table,List.replicate_succ,List.cons_append]
      exact selected _ _ true (ih (i+1) f (by omega) (by omega))

def routine (k : ℕ) := (PortSuffix.reader k).seq (table k 0 (count 0 k))

theorem read (s : SystemReader.Input) (p : LiftPath.Path s.n k) (xs : Bits) :
    (routine k).Emits (s.encode ++ (ResidualPath.encode p ++ xs)) (header p) := by
  obtain ⟨c,_,_,h⟩ := PortSuffix.execution s p.dimension (ResidualPath.encode p ++ xs)
  exact BitRoutine.chain ⟨_,h⟩ (row p xs 0 _ _ (Nat.zero_add _) (FrameCursor.cap _ _))

open BranchTape LiftPath ResidualStorage
theorem parsed (r : Residual k) (xs : Bits) :
    (routine k).Emits (record r ++ xs) (header r.path) := by
  rw [record,List.append_assoc,List.append_assoc]
  exact read _ _ _

end FlatnessBits.PortIndex
