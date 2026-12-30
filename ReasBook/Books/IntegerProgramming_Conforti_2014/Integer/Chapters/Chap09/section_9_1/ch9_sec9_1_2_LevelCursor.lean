/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelScreen

namespace FlatnessBits.LevelCursor

open Binary Polynomial QueueFields LevelSelect

/-- Test for end of tape, restoring the sign when another level follows. -/
def code : Program :=
  [.pop false 3 1 2,.push false false 4,.push false true 4,.emit false 5,.emit true 5,.halt]

def probe (xs : Bits) := ReadDigits.trace code 4 ⟨0,xs,[],[]⟩

theorem empty : probe [] = some ([false],[],3) := rfl
theorem nonempty (j : ℤ) (xs : Bits) :
    probe (integer j ++ xs) = some ([true],integer j ++ xs,4) := by
  rw [integer,List.cons_append]
  cases h : decide (j < 0) <;> rfl

abbrev Body := ℤ → Option Output

/-- The fuel limits the number of records, not the magnitude of a level.
The loop only processes the actual output of the selection routine. -/
def visit (body : Body) : ℕ → Bits → Option Output
  | 0, _ => none
  | k+1, xs => do
    let ([b],ys,t) ← probe xs | none
    if b then
      let (j,zs,u) ← ReadDigits.int ys
      let (x,v) ← body j
      let r ← visit body k zs
      return cat (x,t+u+v) r
    else
      let (w,v) := RoutineRun.attach [] []
      return (w,t+v)

theorem stop (body : Body) (k : ℕ) : visit body (k+1) [] = some ([],5) := by
  simp [visit,empty,RoutineRun.attached]

theorem next {body : Body} {j : ℤ} {xs x y : Bits} {k t u : ℕ}
    (h : body j = some (x,t)) (hr : visit body k xs = some (y,u)) :
    visit body (k+1) (integer j ++ xs) =
      some (x ++ y,4+(3*j.natAbs.size+4)+t+u+(2*(x.length+y.length)+3)) := by
  simp only [visit,nonempty,ReadDigits.int_spec,h,hr,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,↓reduceIte,cat_spec]

def run (body : Body) (xs : Bits) := visit body (xs.length+1) xs

theorem count (js : List ℤ) : js.length ≤ (plain js).length := by
  induction js with
  | nil => simp [plain]
  | cons j js ih =>
    unfold plain at *
    rw [List.length_cons,List.flatMap_cons,List.length_append,integer,List.length_cons]
    omega

end FlatnessBits.LevelCursor
