/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section
open Polynomial
namespace ANTLocal.Ch20
/-- Source equation20.5 restored after the extraction's trailing colon. -/
noncomputable def oddSplitter {F : Type*} [Field F] [Fintype F] (k : ℕ) : F[X] :=
  X^((Fintype.card F^k-1)/2)-1
theorem oddSplitter_evaluation {F E : Type*} [Field F] [Fintype F] [CommRing E]
    [Algebra F E] (k : ℕ) (a : E) :
    aeval a (oddSplitter (F := F) k)=a^((Fintype.card F^k-1)/2)-1 := by sorry
end ANTLocal.Ch20
