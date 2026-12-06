/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_2

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_2_DirectCost
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Asymptotics

/-!
# Example 4.4.2: diagonal running-time comparison for modular matrix multiplication

Shoup, §4.4 compares the running time `O (m ^ 3 * ℓ ^ 2)` of the direct matrix-multiplication
algorithm (4.2) with the running time `O (m ^ 2 * ℓ ^ 2 + m ^ 3 * ℓ)` of Algorithm 4.4.1, where
`m` is the matrix dimension and `ℓ` is the bit length of the entries and of the modulus. In the
regime `ℓ ≈ m` the two estimates specialize to `O (m ^ 5)` and `O (m ^ 4)`: the diagonal
substitutions are `m ↦ Matrix.DirectCost.cost m M (Matrix.lenBound M)` and `m ↦ C.total m m`, and the
two-variable owners `Matrix.directCost_isBigO` (owned by
`Ch4.Exercise_4_4_2`) and `Ch4.modularMatrixCost_total_isBigO` are reused
rather than restated. `O (·)` is `Asymptotics.IsBigO` and `o (·)` is `Asymptotics.IsLittleO` over
`atTop`.
-/

namespace Ch4

public section

/-- Example 4.4.2 (1): at `ℓ ≈ m`, taken as the exact diagonal substitution `ℓ = m`, the direct
algorithm (4.2) has running time `O (m ^ 5)`: the diagonal direct cost
`m ↦ Matrix.DirectCost.cost m M (Matrix.lenBound M)` is big-`O` of `m ↦ m ^ 5` along `atTop`. -/
theorem originalCost_diagonal_isBigO {M : ℤ} (hM : 2 ≤ M) :
    (fun m : ℕ ↦ ((Matrix.DirectCost.cost m M (Matrix.lenBound M) : ℕ) : ℝ)) =O[atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ 5) :=
  sorry

/-- Example 4.4.2 (2): at `ℓ ≈ m`, taken as the exact diagonal substitution `ℓ = m`, Algorithm 4.4.1
has running time `O (m ^ 4)`: the diagonal total cost `m ↦ C.total m m` is big-`O` of `m ↦ m ^ 4`
along `atTop`, obtained from `modularMatrixCost_total_isBigO` at `p = (m, m)`. -/
theorem modularCost_diagonal_isBigO {k : ℕ → ℕ} (C : ModularMatrixCost k)
    (hk : minimalLengthCost k) :
    (fun m : ℕ ↦ ((C.total m m : ℕ) : ℝ)) =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ 4) :=
  sorry

/-- Example 4.4.2 (3): at `ℓ = m` the diagonal direct bound `m ^ 5` is little-`o` of the diagonal
modular bound `m ^ 4`, i.e. `m ^ 5 =o[atTop] m ^ 4`, so Algorithm 4.4.1 is an asymptotic
improvement over (4.2). -/
theorem diagonal_four_isLittleO_five :
    (fun m : ℕ ↦ (m : ℝ) ^ 4) =o[atTop] (fun m : ℕ ↦ (m : ℝ) ^ 5) :=
  sorry

end

end Ch4


public section

namespace Ch4.ModularMatrixRAM

open ANTLocal.IntRAM

/-- For the concrete regime ell=m the two actual programs have the quoted
quintic and quartic upper bounds. -/
theorem actual_diagonal_matrix_bounds (wordC wordD sizeC : ℕ) :
    ∃ classical modular : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (m M : ℕ), 0 < m → m ≤ M → bitLength M = m →
      ∀ (F : SourceWordPrimeFamily (bitLength M) (M ^ 2 * m) wordC wordD sizeC)
        (A B : Matrix (Fin m) (Fin m) ℤ),
        (∀ i j, (A i j).natAbs ≤ M ∧ (B i j).natAbs ≤ M) →
        ComputesWithin classical ((m : ℤ) :: (entries A ++ entries B))
          (entries (A * B)) (K * (m : ℝ) ^ 5) C d ∧
        ComputesRawWithin modular (sourceWordPrimeHeader m M F ++ serialize (entries A ++ entries B))
          (serialize (entries (A * B))) (K * (m : ℝ) ^ 4) C d := by
  sorry

end Ch4.ModularMatrixRAM
