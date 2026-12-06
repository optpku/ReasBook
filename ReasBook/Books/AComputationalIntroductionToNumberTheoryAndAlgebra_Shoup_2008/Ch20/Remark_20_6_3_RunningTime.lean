/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Size

/-!
# The Stage-1 cost of Algorithm B1 (Berlekamp), and its running-time bound

Reusable foundation for `Ch20/Remark_20_6_3.lean` (source Remark 20.6.3, §20.5 "Factoring
polynomials: Berlekamp's algorithm", paragraph "Stage 1: Construct a basis for `B`", immediately
after Algorithm B1). The source records the correctness of Algorithm B1 and then its running time,
the latter spelled out in the immediately following Theorem 20.10:

> Theorem 20.10. Algorithm B1 uses `O (ℓ³ + ℓ² len (q))` operations in `F`.

Here `ℓ` is the degree of the monic square-free input `f` and `len (q)` is the bit length of the
field size `q = |F|`. The proof is "just a matter of counting": computing `α = ξ^q` by repeated
squaring costs `O (len (q))` operations in `E`, hence `O (ℓ² len (q))` operations in `F`; building
the matrix `Q` costs a further `O (ℓ³)` operations in `F`; and Gaussian elimination costs an
additional `O (ℓ³)` operations in `F`.

The concrete number of `F`-operations used by Stage 1 is owned here as the `ℕ`-valued function
`b1Ops ℓ lenq := ℓ^3 + ℓ^2 * lenq`, with its definitional and asymptotic companions. This is the
same per-stage cost pattern as `EdFComplexity.mkCost`/`iterationCost` in
`Ch20/Remark_20_5_6_EDFBound.lean`, and it is the datum consumed by the Stage-1 hypothesis `hB1` of
`Ch20/Remark_20_6_7.lean`.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- The number of operations in `F` used by Algorithm B1's Stage 1 on a monic square-free input of
degree `ℓ`, where `lenq` is the bit length of the field size `q = |F|`: `ℓ³ + ℓ² · lenq`
operations. This is the source's Theorem 20.10 count `O (ℓ³ + ℓ² len (q))` written with the
concrete leading terms — the `ℓ² · lenq` operations for computing `α = ξ^q` by repeated squaring
(absorbing the `O (len q)` `E`-operations) together with the `ℓ³` operations for building `Q` and
the `ℓ³` operations for Gaussian elimination. -/
def b1Ops (ℓ lenq : ℕ) : ℕ :=
  ℓ ^ 3 + ℓ ^ 2 * lenq

/-- The defining formula of the Stage-1 operation count: `b1Ops ℓ lenq = ℓ^3 + ℓ^2 * lenq`. -/
theorem b1Ops_def (ℓ lenq : ℕ) :
    b1Ops ℓ lenq = ℓ ^ 3 + ℓ ^ 2 * lenq :=
  sorry

/-- Nonnegativity of the Stage-1 operation count in `F`. -/
theorem b1Ops_nonneg (ℓ lenq : ℕ) :
    0 ≤ b1Ops ℓ lenq :=
  sorry

/-- The asymptotic (`∃ C`) form of Theorem 20.10: there is a constant `C` with
`b1Ops ℓ lenq ≤ C · (ℓ³ + ℓ² · lenq)` for all `ℓ, lenq`, the concrete-constant reading of
"Algorithm B1 uses `O (ℓ³ + ℓ² len (q))` operations in `F`" for downstream numeric use. -/
theorem b1Ops_le :
    ∃ C : ℝ, ∀ ℓ lenq : ℕ,
      (b1Ops ℓ lenq : ℝ) ≤ C * ((ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (lenq : ℝ)) :=
  sorry

/-- Theorem 20.10 at `Filter.atTop` (the chapter's running-time convention, as in
`Ch20/Proposition_20_5_12.lean`): the Stage-1 operation count `b1Ops ℓ lenq` in `F`, viewed as a
function of the degree `ℓ` with the field-size logarithm `lenq` fixed, is `=O[atTop]` of
`ℓ³ + ℓ² · lenq` as `ℓ → ∞`. -/
theorem b1Ops_isBigO (lenq : ℕ) :
    (fun ℓ : ℕ ↦ (b1Ops ℓ lenq : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (lenq : ℝ)) :=
  sorry

end EdFComplexity
