/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Proposition_4_2_1

/-! # Definition 4 2 1: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

def euclidMatrix (a b : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | i + 1 => euclidStepMatrix (Euclid.q a b (i + 1)) * euclidMatrix a b i

theorem euclid_matrix_expansion (a b i : ℕ) (hab : b ≤ a) (hi : i ≤ Euclid.divisions a b) :
    (euclidMatrix a b i).mulVec ![(a : ℤ), (b : ℤ)] =
      ![(Euclid.r a b i : ℤ), (Euclid.r a b (i + 1) : ℤ)] := by sorry

end ANT.Ch4

end
