/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalSweep
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordOrthogonalTable
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordShear
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBasisColumns
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClosestInteger

/-! Arithmetic receipts for the size-reduction loops. Each scalar
projection is evaluated on the current columns. The count does not
include expression assembly, word preparation or host control. -/
namespace FlatnessBits.WordSweep
open Conforti96 RationalOrthogonal
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def shear (j k : Fin n) : Option (Change n × ℕ) := do
  let (X,t) ← WordBasisColumns.run B U
  let (T,u) ← WordOrthogonalTable.run X n
  let (x,v) ← WordOrthogonalRatio.run (X j) (T k)
  let (q,w) ← ClosestInteger.run x
  let (V,z) ← WordShear.run U j k q
  return (V,t+u+v+w+z)

def shearCost (j k : Fin n) :=
  WordBasisColumns.cost B U + WordOrthogonalTable.cost (columns B U) n +
  WordOrthogonalRatio.cost (columns B U j) (orth B U k) + ClosestInteger.cost (coeff B U j k) +
  WordShear.cost U j k (round (coeff B U j k))

theorem shear_spec (j k : Fin n) (h : k < j) :
    shear B U j k = some (RationalSweep.shear B U j k,shearCost B U j k) := by
  simp only [shear,WordBasisColumns.execution,WordOrthogonalTable.execution,
    WordOrthogonalRatio.execution,ClosestInteger.execution,WordShear.execution _ _ _ _ h,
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
    · have hk : (⟨j.val-(m+1),by omega⟩ : Fin n) < j := Fin.mk_lt_mk.mpr (by omega)
      simp [column,ih,h,shear_spec _ _ _ _ hk,RationalSweep.column,columnCost]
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

end FlatnessBits.WordSweep
