/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalOrthogonal
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordProjection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordOrthogonalStep

/-! Evaluate the printed Gram–Schmidt sums on rational input. The
original vector x is fixed during a scan. Only the accumulator r changes.
The subtotal counts the word projections and updates including rational
reduction. Host indexing, traversal and table updates are excluded. -/
namespace FlatnessBits.WordOrthogonalTable
open Conforti96.RationalOrthogonal InnerProductSpace
variable {n : ℕ}

def scan (x : Vec n) (T : Table n) : List (Fin n) → Vec n → Option (Vec n × ℕ)
  | [], r => some (r,0)
  | i::is, r => do
    let (q,t) ← WordOrthogonalRatio.run x (T i)
    let (s,u) ← WordOrthogonalStep.run r (T i) q
    let (v,w) ← scan x T is s
    return (v,t+u+w)

def scanCost (x : Vec n) (T : Table n) : List (Fin n) → Vec n → ℕ
  | [], _ => 0
  | i::is, r =>
    let q := ratio x (T i)
    WordOrthogonalRatio.cost x (T i) + WordOrthogonalStep.cost r (T i) q +
      scanCost x T is (r - q • T i)

theorem scan_spec (x : Vec n) (T : Table n) (is : List (Fin n)) (r : Vec n)
    (h : is.Nodup) : scan x T is r =
    some (r - ∑ i ∈ is.toFinset, ratio x (T i) • T i,scanCost x T is r) := by
  induction is generalizing r with
  | nil => simp [scan,scanCost]
  | cons i is ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp h
    have hn : i ∉ is.toFinset := by simpa using hi
    simp only [scan,WordOrthogonalRatio.execution,Option.bind_eq_bind,Option.bind_some,
      WordOrthogonalStep.execution,ratio,ih _ hs,List.toFinset_cons,Finset.sum_insert hn,
      sub_add_eq_sub_sub,scanCost]
    rfl

def column (x : Vec n) (T : Table n) (j : Fin n) :=
  scan x T ((Finset.Iio j).sort (· ≤ ·)) x

def columnCost (x : Vec n) (T : Table n) (j : Fin n) :=
  scanCost x T ((Finset.Iio j).sort (· ≤ ·)) x

theorem column_spec (x : Vec n) (T : Table n) (j : Fin n) :
    column x T j = some (residual x T j,columnCost x T j) := by
  rw [column,scan_spec _ _ _ _ (Finset.sort_nodup _ _),Finset.sort_toFinset]
  rfl

def run (X : Table n) : ℕ → Option (Table n × ℕ)
  | 0 => some (0,0)
  | m+1 => do
    let (T,t) ← run X m
    if h : m < n then
      let j : Fin n := ⟨m,h⟩
      let (v,u) ← column (X j) T j
      return (Function.update T j v,t+u)
    else return (T,t)

def cost (X : Table n) : ℕ → ℕ
  | 0 => 0
  | m+1 => if h : m < n then
      let j : Fin n := ⟨m,h⟩
      cost X m + columnCost (X j) (table X m) j
    else cost X m

theorem execution (X : Table n) (m : ℕ) : run X m = some (table X m,cost X m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < n <;> simp [run,ih,h,table,cost,column_spec]

theorem realizes (X : Table n) (m : ℕ) (j : Fin n) (hj : j.val < m) :
    (run X m).map (fun z ↦ embed (z.1 j)) =
      some (gramSchmidt ℝ (fun i ↦ embed (X i)) j) := by
  rw [execution,Option.map_some]
  exact congrArg some (Conforti96.RationalOrthogonal.realizes X m j hj)

end FlatnessBits.WordOrthogonalTable
