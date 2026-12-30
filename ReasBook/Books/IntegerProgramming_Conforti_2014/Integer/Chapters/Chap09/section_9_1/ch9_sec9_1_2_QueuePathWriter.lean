/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedVectorWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualPath

/-! Emit the signed data of all affine substitutions in (9.9).
Widths and traversal of the typed path are still host operations. -/
namespace FlatnessBits.QueuePathWriter
open Polynomial QueueBuild QueueFields SignedVectorWriter
variable {k n : ℕ}

def fields : {n : ℕ} → LiftPath.Path k n → List ℤ
  | _, .stop => []
  | _, .step D o rest =>
    (List.ofFn (fun i ↦ D i)).flatMap List.ofFn ++ List.ofFn o ++ fields rest

theorem data (p : LiftPath.Path k n) : (fields p).flatMap integer = ResidualPath.encode p := by
  induction p with
  | stop => rfl
  | step D o rest ih =>
    simp only [fields,ResidualPath.encode,ResidualPath.rows,List.flatMap_append,
      List.flatMap_assoc,ih,vector]
    rfl

def emit (p : LiftPath.Path k n) := QueueBuild.collect put (fields p)

theorem certified (p : LiftPath.Path k n) :
    Writes (emit p) (ResidualPath.encode p) (limit SignedOutput.bound) := by
  rw [← data]
  exact writes put integer signed (fun _ ↦ List.cons_ne_nil _ _) _

end FlatnessBits.QueuePathWriter
