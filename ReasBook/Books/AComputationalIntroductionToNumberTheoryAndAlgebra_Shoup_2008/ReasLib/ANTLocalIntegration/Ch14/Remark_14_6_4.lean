/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_4_Elimination

open Matrix

/-!
# Remark 14.6.4: the basic version of Gaussian elimination

The source describes the basic Gaussian elimination algorithm of Section 14.4 with input an
`m × n` matrix `A : Matrix (Fin m) (Fin n) F` over a field `F` and with the algorithm of Fig. 14.1.

The concrete run data — the copy `B ← A` of the input, the pivot search of steps 3–6, the
swap/scale/clear-column steps 8–13, the column loop of step 2, and the recorded elementary row
operations of the three source types — is owned by
`Matrix.GaussianElimination.Run`, `Matrix.GaussianElimination.stepColumn`,
`Matrix.GaussianElimination.runAux` and `Matrix.GaussianElimination.rref` in
`Ch14/Remark_14_6_4_Elimination.lean`.

Fig. 14.1 has exactly one output (step 14, `output B`), and the run input is the original matrix
`A` (step 1, `B ← A`). The declarations below record that data contract for the item.
-/

public section

namespace Matrix.GaussianElimination

variable {F : Type u} [Field F] {m n : ℕ}

/-- Remark 14.6.4: the basic Gaussian elimination run of Fig. 14.1 applied to the input
`m × n` matrix `A` over the field `F`. The run `rref A` bundles the copy `B ← A` of step 1 as its
input, the elementary row operations `rrefOps A` recorded by the pivot search of steps 3–6, the
swap/scale/clear-column steps 9–13, and the column loop of step 2, and the output matrix
`rrefB A` of the single output step 14, together with the run law that this output is the fold of
the recorded operations over `A`. -/
theorem remark_14_6_4_run (A : Matrix (Fin m) (Fin n) F) :
    (rref A).A = A ∧ rrefB A = (runAux n A 0 (Nat.zero_le _) []).1 ∧
      (rref A).B = (rref A).ops.foldl (fun C op ↦ op.act C) A := sorry

end Matrix.GaussianElimination

end
