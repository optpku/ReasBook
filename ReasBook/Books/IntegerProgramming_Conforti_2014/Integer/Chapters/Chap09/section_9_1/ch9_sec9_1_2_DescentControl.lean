/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentFixed
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentProjection

namespace FlatnessBits.DescentControl
open Binary BranchSearch LiftPath DescentExit DescentSplice DescentJobs FieldBranch BitRoutine
variable {m n : ℕ}

def label (A : Matrix (Fin m) (Fin (n+1)) ℚ) : WordCases.Case m → Bits
  | .empty => [false, false]
  | .unbounded => [false, true]
  | .full => [true, false]
  | .fixed i => true :: true :: frame (vector (FixedProjection.direction A i))

structure Step where
  inspect : BitRoutine
  rounding : BitRoutine
  prepare : BitRoutine

def Eligible (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (d : Fin (n+1) → ℤ) :=
  (∃ i, scan A b = some i ∧ d = FixedProjection.direction A i) ∨
  ∃ z : FlatDirectionCertificate (rational_matrix_polyhedron A b), d = z.val

/-- Three arithmetic specifications on the original data. No child answer is an input. -/
structure Valid (n : ℕ) (s : Step) : Prop where
  inspect : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) c t,
    RowClassification.inspect A b (system A b) = some (c,t) →
    s.inspect.Emits (system A b) (label A c)
  rounding : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) t,
    RowClassification.inspect A b (system A b) = some (.full,t) → ∀ y c u,
    NormalizedRounding.solve A b = some (y,c,u) → s.rounding.Emits (system A b) y
  prepare : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) → ∀ d, Eligible A b d →
    s.prepare.Emits (frame (vector d) ++ system A b) (jobs A b d)

def control (s : Step) (child box : BitRoutine) :=
  branch (branch GraphJoin.erase box) (branch (terminal s.rounding) (s.prepare.seq (runner child)))

def runStep (s : Step) (child box : BitRoutine) :=
  (GraphJoin.together s.inspect MatrixCommit.copyBits).seq (control s child box)

end FlatnessBits.DescentControl
