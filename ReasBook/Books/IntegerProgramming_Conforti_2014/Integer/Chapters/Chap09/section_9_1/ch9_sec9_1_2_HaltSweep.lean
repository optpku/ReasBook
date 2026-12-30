/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltProject
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapStop

namespace FlatnessBits.HaltSweep
open Conforti96 RationalOrthogonal
variable {n : ℕ} (B : RationalBasis n) (U : Change n)

def shear (j k : Fin n) : Option (Change n × ℕ) := do
  let (x,t) ← HaltProject.coefficient B U j k ColumnWire.trialLimit
  let (q,w) ← ClosestInteger.run x
  let (V,z) ← TimedSelect.run U j k q
  return (V,t+w+z)


theorem shear_eq : @shear n = @LoadedSweep.shear n := by
  funext A V j k
  simp only [shear,LoadedSweep.shear,HaltProject.coefficient_eq]

def column (j : Fin n) : ℕ → Option (Change n × ℕ)
  | 0 => some (U,0)
  | m+1 => do
    let (V,t) ← column j m
    if h : m < j.val then
      let (W,u) ← shear B V j ⟨j.val-(m+1),by omega⟩
      return (W,t+u)
    else return (V,t)


theorem column_eq : @column n = @LoadedSweep.column n := by
  funext A V j m
  induction m with
  | zero => rfl
  | succ m ih => simp only [column,LoadedSweep.column,ih,shear_eq]

def run : ℕ → Option (Change n × ℕ)
  | 0 => some (U,0)
  | m+1 => do
    let (V,t) ← run m
    if h : m < n then
      let (W,u) ← column B V ⟨m,h⟩ m
      return (W,t+u)
    else return (V,t)


theorem run_eq : @run n = @LoadedSweep.run n := by
  funext A V m
  induction m with
  | zero => rfl
  | succ m ih => simp only [run,LoadedSweep.run,ih,column_eq]

end FlatnessBits.HaltSweep
