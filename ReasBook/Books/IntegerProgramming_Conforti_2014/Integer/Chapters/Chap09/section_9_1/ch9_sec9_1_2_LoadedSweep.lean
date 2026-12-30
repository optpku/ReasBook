/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TimedSelect
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SweepCharge

/-! The existing sweep with one coefficient and the complete change matrix. -/
namespace FlatnessBits.LoadedSweep
open Conforti96 RationalOrthogonal
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def shear (j k : Fin n) : Option (Change n × ℕ) := do
  let (x,t) ← FieldsPair.coefficient B U j k ColumnWire.trialLimit
  let (q,w) ← ClosestInteger.run x
  let (V,z) ← TimedSelect.run U j k q
  return (V,t+w+z)

def shearCost (j k : Fin n) :=
  FieldsPair.cost B U j k ColumnWire.trialLimit + ClosestInteger.cost (coeff B U j k) +
  TimedSelect.cost U j k (round (coeff B U j k))

theorem shear_spec (j k : Fin n) :
    shear B U j k = some (RationalSweep.shear B U j k,shearCost B U j k) := by
  simp only [shear,FieldsPair.execution,ClosestInteger.execution,TimedSelect.execution _ _ _ _,
    Option.bind_eq_bind,Option.bind_some]
  rfl

def column (j : Fin n) : ℕ → Option (Change n × ℕ)
  | 0 => some (U,0)
  | m+1 => do
    let (V,t) ← column j m
    if h : m < j.val then
      let (W,u) ← shear B V j ⟨j.val-(m+1),by omega⟩
      return (W,t+u)
    else return (V,t)

def columnCost (j : Fin n) : ℕ → ℕ
  | 0 => 0
  | m+1 => if h : m < j.val then
      columnCost j m + shearCost B (RationalSweep.column B U j m) j ⟨j.val-(m+1),by omega⟩
    else columnCost j m

theorem column_spec (j : Fin n) (m : ℕ) :
    column B U j m = some (RationalSweep.column B U j m,columnCost B U j m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < j.val
    · simp [column,ih,h,shear_spec,RationalSweep.column,columnCost]
    · simp [column,ih,h,RationalSweep.column,columnCost]

def run : ℕ → Option (Change n × ℕ)
  | 0 => some (U,0)
  | m+1 => do
    let (V,t) ← run m
    if h : m < n then
      let (W,u) ← column B V ⟨m,h⟩ m
      return (W,t+u)
    else return (V,t)

def cost : ℕ → ℕ
  | 0 => 0
  | m+1 => if h : m < n then
      cost m + columnCost B (RationalSweep.sweep B U m) ⟨m,h⟩ m
    else cost m

theorem execution (m : ℕ) : run B U m = some (RationalSweep.sweep B U m,cost B U m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : m < n <;> simp [run,ih,h,column_spec,RationalSweep.sweep,cost]

theorem combine {x y a b : ℕ} (hx : x ≤ TimedSelect.cap a) (hy : y ≤ TimedSelect.cap b) :
    x+y ≤ TimedSelect.cap (a+b) := (Nat.add_le_add hx hy).trans (TimedSelect.cap_add _ _)

open SweepCharge (cap)
variable (p : Polynomial ℕ) (hp : SweepCharge.Bounds p)
include hp

theorem single (j k : Fin n) :
    shearCost B U j k ≤ cap p B.encodingSize (WordSweep.shearCost B U j k) := by
  let s := WordBasisColumns.cost B U + WordOrthogonalTable.cost (columns B U) n +
    WordOrthogonalRatio.cost (columns B U j) (orth B U k) + ClosestInteger.cost (coeff B U j k)
  have h : WordBasisColumns.cost B U ≤ s :=
    (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  apply le_trans _ (SweepCharge.cost B U j k p hp s (round (coeff B U j k)) h)
  unfold shearCost s
  omega

theorem column_bound (j : Fin n) (m : ℕ) :
    columnCost B U j m ≤ cap p B.encodingSize (WordSweep.columnCost B U j m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [columnCost,WordSweep.columnCost]
    split
    · exact SweepCharge.combine p _ ih (single _ _ p hp _ _)
    · exact ih

theorem bound (m : ℕ) :
    cost B U m ≤ cap p B.encodingSize (WordSweep.cost B U m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [cost,WordSweep.cost]
    split
    · exact SweepCharge.combine p _ ih (column_bound _ _ p hp _ _)
    · exact ih

end FlatnessBits.LoadedSweep
