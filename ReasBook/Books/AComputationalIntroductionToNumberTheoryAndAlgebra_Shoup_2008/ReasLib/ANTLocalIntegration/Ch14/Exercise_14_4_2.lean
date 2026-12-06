/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_4_2_Rank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

/-!
# Exercise 14.4: a random row vector rarely kills a non-zero matrix

Shoup, §14.2, Exercise 14.4: let `F` be a finite field and let `A` be a non-zero `m × n` matrix
over `F`. Choosing a row vector `v : Fin m → F` uniformly at random, the probability that
`v ᵥ* A` is the zero vector is at most `1 / |F|`.

The uniform probability is encoded by counting: the reusable zero-set and kernel-count owner
`rowMulZeroSet` with the integer bound `|F| · #{v : v ᵥ* A = 0} ≤ |F|^m` lives in the directly
importable sibling module `Ch14.Exercise_14_4_2_Rank`. Below we retain the source-facing
probability reading as a ratio bound over `ℚ`, together with the canonical `#check` anchors for
the row action `λ_A = Matrix.vecMulLinear`.
-/

public section

open Matrix Ch14

namespace Ch14

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- Exercise 14.4.2. Let `F` be a finite field and `A : Matrix (Fin m) (Fin n) F` a non-zero
matrix. Choosing `v : Fin m → F` uniformly at random, the probability that `v ᵥ* A` is the zero
vector is at most `1 / |F|`, phrased as the ratio bound
`#{v : v ᵥ* A = 0} / |F|^m ≤ 1 / |F|`. -/
theorem probability_rowMulVec_eq_zero_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (hA : A ≠ 0) :
    ((rowMulZeroSet A).card : ℚ) / (Fintype.card F ^ m : ℚ) ≤ 1 / (Fintype.card F : ℚ) :=
  sorry

end Ch14

end

-- Canonical reuse: the row action `λ_A` of Definition 14.4.1 is mathlib's `Matrix.vecMulLinear`,
-- with value rule `vecMulLinear_apply`, and finite-vector-space cardinality is
-- `Module.card_eq_pow_finrank`.
#check @Matrix.vecMulLinear
#check @Matrix.vecMulLinear_apply
#check @Module.card_eq_pow_finrank

/-! The next printed exercise, 14.5, is included in the same JSON entry. -/
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch14
open Matrix ANTLocal.IntRAM ANTLocal.RandomIntRAM ANTLocal.MatrixEncoding

def productTrial {p m : ℕ} (A B C : Matrix (Fin m) (Fin m) (ZMod p)) (v : Fin m → ZMod p) : Prop :=
  (v ᵥ* A) ᵥ* B = v ᵥ* C

def productAccepts {p m : ℕ} (A B C : Matrix (Fin m) (Fin m) (ZMod p))
    (samples : Fin 10 → Fin m → ZMod p) : Prop :=
  ∀ i, productTrial A B C (samples i)

theorem productTrial_accepts_equal {p m : ℕ} (A B : Matrix (Fin m) (Fin m) (ZMod p))
    (samples : Fin 10 → Fin m → ZMod p) : productAccepts A B (A * B) samples := by sorry

theorem productTrial_failure_count {p m : ℕ} (hp : p.Prime)
    (A B C : Matrix (Fin m) (Fin m) (ZMod p)) (hC : C ≠ A * B) :
    1000 * Nat.card {s : Fin 10 → Fin m → ZMod p // productAccepts A B C s} ≤
      Nat.card (Fin 10 → Fin m → ZMod p) := by sorry

/-- The random vector test uses ten independent trials and matrix-vector products. -/
theorem verify_matrix_product :
    ∃ code : RandomIntRAM.Program, ∃ C₀ Cmem dmem : ℕ, 0 < C₀ ∧
      ∀ p m : ℕ, p.Prime → 0 < m →
      ∀ A B C : Matrix (Fin m) (Fin m) (ZMod p),
        let input := [(p : ℤ), (m : ℤ)] ++ residueEntries A ++ residueEntries B ++ residueEntries C
        ExpectedWithin code input (fun out => out = [0] ∨ out = [1])
          ((C₀ : ℝ≥0∞) * (m : ℝ≥0∞) ^ 2 * (bitLength (p : ℤ) : ℝ≥0∞) ^ 2) Cmem dmem ∧
        (C = A * B → outcomeProbability code noOracles input (· = [1]) = 1) ∧
        (C ≠ A * B → (999 / 1000 : ℝ≥0∞) ≤ outcomeProbability code noOracles input (· = [0])) := by
  sorry

end ANTLocal.Ch14
