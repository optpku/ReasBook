/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltEllipsoid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerResidual

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_TagReader

namespace FlatnessBits.HaltResidual
open LiftPath
open MarkerResidual (Active legal)
variable {k : ℕ}
def answer (r : Residual k) (h : Active r) : Option (Bits × ℕ) :=
  match e : r.ellipsoid with
  | none => none
  | some xs => do
    let a := RoutineRun.attach [] xs
    let (zs,t) ← HaltEllipsoid.onTape k false a.1 (legal r h e)
    let (bs,v) := RoutineRun.attach [] zs
    return (bs,a.2+t+v)


theorem answer_eq : @answer k = @MarkerResidual.answer k := by
  unfold answer MarkerResidual.answer
  rw [HaltEllipsoid.onTape_eq]
  rfl

def visit (r : Residual k) (h : Active r) : Option (BranchStep.Result k × ℕ) := do
  let (ys,t) ← answer r h
  let (a,v) ← TagReader.interpret r.s.n ys
  let (y,w) ← BranchResponse.dispatch r a
  return (y,t+v+w)


theorem visit_eq : @visit k = @MarkerResidual.visit k := by
  unfold visit MarkerResidual.visit
  rw [answer_eq,TagReader.same]

end FlatnessBits.HaltResidual
