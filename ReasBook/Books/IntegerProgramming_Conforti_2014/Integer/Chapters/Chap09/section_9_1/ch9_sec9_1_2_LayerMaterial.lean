/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerShare

namespace FlatnessBits.LayerMaterial
open QueueBuild QueueFields SignedVectorWriter Polynomial LayerBatch
variable {m n : ℕ}

/-- Serialize the matrix returned by the coordinate transformation in row order.
Integer output uses the same signed words as the reconstruction writer. -/
def matrix (T : Matrix (Fin m) (Fin n) ℤ) :=
  QueueBuild.collect put ((List.ofFn fun i => T i).flatMap List.ofFn)

theorem matrix_ok (T : Matrix (Fin m) (Fin n) ℤ) :
    Writes (matrix T) (LayerColumns.data T) (QueueBuild.limit SignedOutput.bound) := by
  have h := writes put integer signed (fun _ => List.cons_ne_nil _ _)
    ((List.ofFn fun i => T i).flatMap List.ofFn)
  rw [List.flatMap_assoc] at h
  exact h

def entry (r : Record n) :=
  cat (cat (put r.1) (QueueBuild.collect put (List.ofFn r.2.1))) (RoutineRun.attach [] r.2.2)

noncomputable def entryBudget :=
  QueueBuild.pair (QueueBuild.pair SignedOutput.bound (QueueBuild.limit SignedOutput.bound)) (2 * X + 2)

theorem entry_ok (r : Record n) :
    Writes (entry r) (LayerUnpack.plain r) entryBudget := by
  have h := writes put integer signed (fun _ => List.cons_ne_nil _ _) (List.ofFn r.2.1)
  refine combine (combine (signed r.1) h) ?_
  refine ⟨2 * r.2.2.length + 2,?_,?_⟩
  · rw [RoutineRun.attached]
    simp
  · simp

def emit : ProjectedLayers.Result n → Output
  | none => RoutineRun.attach [] []
  | some (c,rs) => cat (matrix c.T) (QueueBuild.collect entry rs)

noncomputable def budget :=
  QueueBuild.pair (QueueBuild.limit SignedOutput.bound) (QueueBuild.limit entryBudget)

theorem certified (r : ProjectedLayers.Result n) :
    Writes (emit r) (LayerShare.input r) budget := by
  rcases r with _ | ⟨c,rs⟩
  · refine ⟨2,by simp [emit,LayerShare.input,RoutineRun.attached],?_⟩
    simp only [budget, QueueBuild.pair, eval_add,eval_mul,eval_X,eval_ofNat]
    omega
  exact combine (matrix_ok c.T) (writes entry LayerUnpack.plain entry_ok
    (fun y => by simp [LayerUnpack.plain,integer]) rs)

end FlatnessBits.LayerMaterial
