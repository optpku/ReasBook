/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_2_1

/-! # Remark 4 2 2: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

theorem euclid_matrix_coefficients (a b i : ℕ) (hab : b ≤ a)
    (hi : i ≤ Euclid.divisions a b) :
    euclidMatrix a b i = !![Euclid.s a b i, Euclid.t a b i;
      Euclid.s a b (i + 1), Euclid.t a b (i + 1)] ∧
    (euclidMatrix a b i).det = (-1 : ℤ) ^ i ∧
    Euclid.s a b i * Euclid.t a b (i + 1) -
      Euclid.t a b i * Euclid.s a b (i + 1) = (-1 : ℤ) ^ i := by sorry

end ANT.Ch4

end
