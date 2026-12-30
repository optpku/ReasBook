/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldInterval

namespace FlatnessBits.FieldRows
open BranchSearch FieldInterval
variable {m n : ℕ}

def compileRows {α : Type} (ct : Option (α × ℕ)) (gd : Option (ℕ × ℕ))
    (l u : ℚ) (body : α → LevelCursor.Body)
    (head : α → Bits → Option (Bits × ℕ)) := do
  let (c,t) ← ct
  let (g,k) ← gd
  let ((xs,v),e) ← screen g l u
  let (ys,w) ← LevelCursor.run (body c) xs
  let (r,h) ← head c ys
  return (r,t+k+e+(v+w)+h)

theorem splice {α : Type} (ct : Option (α × ℕ)) (gd : Option (ℕ × ℕ))
    (l u : ℚ) (body : α → LevelCursor.Body)
    (head : α → Bits → Option (Bits × ℕ)) :
    compileRows ct gd l u body head =
      LevelRows.stages ct gd (MeasuredLevels.run l u) (fun c g js => do
        let (xs,v) ← LevelScreen.run g js
        let (ys,w) ← LevelCursor.run (body c) xs
        return (ys,v+w)) head := by
  simp only [compileRows,screened,after,LevelRows.stages,Option.bind_eq_bind,
    Option.bind_assoc,Option.pure_def,Option.bind_some]

def run (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) (l u : ℚ) :=
  compileRows (RowTransform.cut d l u) (RowGcd.run d) l u
    (fun c => LevelChildFields.body c A b) LevelHeader.run

theorem agrees (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (d : Fin (n+1) → ℤ) :
    run A b d = LevelRows.run A b d := by
  funext l u
  rw [run,splice]
  rfl

end FlatnessBits.FieldRows
