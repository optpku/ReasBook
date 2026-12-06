/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Proposition 4 2 1: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

def euclidStepMatrix (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -q]

theorem euclid_matrix_step (a b i : ℕ) (hab : b ≤ a)
    (hi : 1 ≤ i) (hi' : i ≤ Euclid.divisions a b) :
    (euclidStepMatrix (Euclid.q a b i)).mulVec
      ![(Euclid.r a b (i - 1) : ℤ), (Euclid.r a b i : ℤ)] =
      ![(Euclid.r a b i : ℤ), (Euclid.r a b (i + 1) : ℤ)] := by sorry

end ANT.Ch4

end
