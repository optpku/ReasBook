/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Size

/-!
# Stage-1 and Stage-2 cost owners for Berlekamp's factoring algorithm

Reusable cost owners for `Ch20/Remark_20_8_4.lean` (source Remark 20.8.4, chapter 20, §20.7
"Notes"). A straightforward implementation of Berlekamp's algorithm using fast polynomial
arithmetic uses an expected number of `O(ℓ^3 + ℓ^(1 + o(1)) len q)` operations in `F`, where `ℓ` is
the degree of the input and `len q` (`Nat.size q`) is the bit length of the field size `q = |F|`;
the term `ℓ^3` may be replaced by `ℓ^ω`, where `ω` is the exponent of matrix multiplication.

The two cost owners below are the two stages of the complete algorithm, matching Theorem 20.10
and Theorem 20.11: `berlekampStage1Ops` is the Stage-1 count `ℓ^ω + ℓ^2 · len q` with the cubic
elimination term replaced by the matrix-multiplication term `ℓ^ω`, and `berlekampStage2Ops` is
the Stage-2 expected count with the `len r · ℓ^2 · len q` shape. The `max ℓ 1` guard only keeps the
real power meaningful at `ℓ = 0`; `Nat.size` reads the chapter's `len`.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- Stage-1 cost of Berlekamp's algorithm using fast polynomial arithmetic on an input of degree
`ℓ`, where `lenq` is the bit length of the field size `q = |F|` and `ω` is the exponent of matrix
multiplication: `(max ℓ 1) ^ ω + (max ℓ 1) ^ 2 * lenq`. At `ω = 3` this is the Theorem 20.10 count
`ℓ^3 + ℓ^2 · len q`; the `max ℓ 1` keeps the real power meaningful at `ℓ = 0`. -/
noncomputable def berlekampStage1Ops (ℓ lenq : ℕ) (ω : ℝ) : ℝ :=
  (max ℓ 1 : ℝ) ^ ω + (max ℓ 1 : ℝ) ^ 2 * (lenq : ℝ)

/-- Definitional companion for `berlekampStage1Ops`: the Stage-1 count is
`(max ℓ 1) ^ ω + (max ℓ 1) ^ 2 * lenq`. -/
theorem berlekampStage1Ops_def (ℓ lenq : ℕ) (ω : ℝ) :
    berlekampStage1Ops ℓ lenq ω = (max ℓ 1 : ℝ) ^ ω + (max ℓ 1 : ℝ) ^ 2 * (lenq : ℝ) := sorry

/-- The Stage-1 operation count is nonnegative for a nonnegative matrix-multiplication
exponent. -/
theorem berlekampStage1Ops_nonneg (ℓ lenq : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ berlekampStage1Ops ℓ lenq ω := sorry

/-- At `ω = 3` the Stage-1 operation count `berlekampStage1Ops ℓ lenq 3` is dominated by the
Theorem 20.10 expression `ℓ^3 + ℓ^2 · len q` as `ℓ → ∞` with `lenq` fixed. -/
theorem berlekampStage1Ops_isBigO (lenq : ℕ) :
    (fun ℓ : ℕ ↦ berlekampStage1Ops ℓ lenq 3) =O[atTop]
      (fun ℓ : ℕ ↦ (max ℓ 1 : ℝ) ^ 3 + (max ℓ 1 : ℝ) ^ 2 * (lenq : ℝ)) := sorry

/-- Stage-2 (Algorithm B2) expected cost of Berlekamp's algorithm on an input of degree `ℓ` with
`r` distinct irreducible factors: `len r · ℓ^2 · len q`, where `len r` and `len q` are bit lengths
(`Nat.size`) and the `max ℓ 1` guard keeps the count well behaved at `ℓ = 0`. -/
noncomputable def berlekampStage2Ops (ℓ r lenq : ℕ) : ℝ :=
  (Nat.size r : ℝ) * (max ℓ 1 : ℝ) ^ 2 * (lenq : ℝ)

/-- Definitional companion for `berlekampStage2Ops`: the Stage-2 count is
`len r · (max ℓ 1) ^ 2 · len q`. -/
theorem berlekampStage2Ops_def (ℓ r lenq : ℕ) :
    berlekampStage2Ops ℓ r lenq = (Nat.size r : ℝ) * (max ℓ 1 : ℝ) ^ 2 * (lenq : ℝ) := sorry

/-- The Stage-2 expected operation count is nonnegative. -/
theorem berlekampStage2Ops_nonneg (ℓ r lenq : ℕ) : 0 ≤ berlekampStage2Ops ℓ r lenq := sorry

end EdFComplexity
