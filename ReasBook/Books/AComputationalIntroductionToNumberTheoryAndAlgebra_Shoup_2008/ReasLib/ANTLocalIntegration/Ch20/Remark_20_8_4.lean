/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_5_4

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_8_4_Operations
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_3_RunningTime

/-!
# Running time of Berlekamp's factoring algorithm

Source Remark 20.8.4 (chapter 20, §20.7 "Notes"). A straightforward implementation of Berlekamp's
algorithm using fast polynomial arithmetic uses an expected number of
`O(ℓ^3 + ℓ^(1 + o(1)) len q)` operations in `F`, where `ℓ` is the degree of the input and `len q`
(`Nat.size q`) is the bit length of the field size `q = |F|`; the term `ℓ^3` may be replaced by
`ℓ^ω`, where `ω` is the exponent of matrix multiplication.

This file owns the asymptotic reductions of the remark, conditional on the fast-arithmetic
Stage-1 and Stage-2 cost models (no concrete expected weighted-count owner for the complete
algorithm is available here). Clause (1) absorbs the fast-arithmetic correction `ℓ^(1 + o(1))`
into `ℓ^2`: assuming the Stage-1 count with the correction and the Stage-2 expected
`O(len r · ℓ^2 · len q)` term (Theorem 20.11), with `len r ≤ len ℓ`, it derives the
`ℓ^2 · len ℓ · len q` contribution of Remark 20.6.7 / Theorem 20.12. Clause (2) replaces the
cubic Stage-1 term by the matrix-multiplication exponent `ω`. Clause (3) records the underlying
cubic-to-`ℓ^ω` comparison between the concrete Stage-1 counts.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- Remark 20.8.4 (1). Conditional reduction towards the expected operation count
`O(ℓ^3 + ℓ^(1 + o(1)) len q)` of a straightforward implementation of Berlekamp's algorithm using
fast polynomial arithmetic, where `ℓ` is the degree of the input and `len q` (`Nat.size q`) is the
bit length of the field size `q = |F|`. This theorem does not construct or prove the concrete
expected weighted Stage-1 operation count of the source; it assumes the fast-arithmetic cost
models `hB1` and `hB2` below.

Under the modeling hypotheses that the Stage-1 fast-arithmetic count of `Ecost` is bounded by
`(max ℓ 1) ^ 3 + (max ℓ 1) ^ (1 + ε ℓ) * lenq` with `ε =o[atTop] (fun _ ↦ 1)` (`hB1`), and that
the Stage-2 expected count is bounded by `berlekampStage2Ops ℓ (r ℓ) lenq` (`hB2`), the reduction
proceeds as follows. Since `r ℓ ≤ ℓ`, we have `len r ≤ len ℓ`, so the Stage-2 factor
`len r len q` becomes `len ℓ len q`: the total is `O[atTop]` of
`(max ℓ 1) ^ 3 + (max ℓ 1) ^ 2 * len ℓ * lenq`, the `ℓ^(1 + o(1))` term absorbed by `ℓ^2`. -/
theorem remark_20_8_4_expectedBigO (lenq : ℕ) (r : ℕ → ℕ) {Ecost : ℕ → ℝ} {ε : ℕ → ℝ}
    (hε : ε =o[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hB1 : Ecost =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (max ℓ 1 : ℝ) ^ 3 + (max ℓ 1 : ℝ) ^ (1 + ε ℓ) * (lenq : ℝ)))
    (hB2 : Ecost =O[Filter.atTop]
      (fun ℓ : ℕ ↦ berlekampStage2Ops ℓ (r ℓ) lenq))
    (hr : ∀ ℓ : ℕ, r ℓ ≤ ℓ) :
    Ecost =O[Filter.atTop]
      (fun ℓ : ℕ ↦
        (max ℓ 1 : ℝ) ^ 3 + (max ℓ 1 : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (lenq : ℝ)) := sorry

/-- Remark 20.8.4 (2). The term `ℓ^3` in the expected operation count of Berlekamp's algorithm may
be replaced by `ℓ^ω`, where `ω` is the exponent of matrix multiplication (`ω ≥ 2`).

`ℓ` is the degree of the input, `len q` (`Nat.size q`) is the bit length of the field size
`q = |F|`, and `len ℓ` is read as `Nat.size ℓ`. The expected cost `Ecost` of the complete algorithm
satisfies the Stage-1 bound of Theorem 20.10 with its cubic term refined, `hB1`, and the Stage-2
expected bound of Theorem 20.11, `hB2` (through `berlekampStage2Ops`); with the number `r` of
distinct irreducible factors bounded by `ℓ` (`hr`, giving `len r ≤ len ℓ`), the total expected
count is `O[atTop]` of `(max ℓ 1) ^ ω + (max ℓ 1) ^ 2 * len ℓ * len q`, the ℓ^ω refinement of the
Theorem 20.12 / Remark 20.6.7 bound `ℓ^3 + ℓ^2 len ℓ len q`. -/
theorem remark_20_8_4_omegaBigO (lenq : ℕ) (r : ℕ → ℕ) {ω : ℝ} (hω : 2 ≤ ω)
    {Ecost : ℕ → ℝ}
    (hB1 : Ecost =O[Filter.atTop]
      (fun ℓ : ℕ ↦ berlekampStage1Ops ℓ lenq ω))
    (hB2 : Ecost =O[Filter.atTop]
      (fun ℓ : ℕ ↦ berlekampStage2Ops ℓ (r ℓ) lenq))
    (hr : ∀ ℓ : ℕ, r ℓ ≤ ℓ) :
    Ecost =O[Filter.atTop]
      (fun ℓ : ℕ ↦
        (max ℓ 1 : ℝ) ^ ω + (max ℓ 1 : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (lenq : ℝ)) := sorry

/-- Remark 20.8.4 (3). The cubic Stage-1 operation count `b1Ops ℓ lenq = ℓ^3 + ℓ^2 len q` of
Algorithm B1 is dominated, as `ℓ → ∞` with `lenq` fixed, by the Stage-1 count
`berlekampStage1Ops ℓ lenq ω = (max ℓ 1) ^ ω + (max ℓ 1) ^ 2 * len q` for every real exponent
`3 ≤ ω`: this is the source's replacement of the term `ℓ^3` by `ℓ^ω`, where `ω` is the exponent of
matrix multiplication (§14.6). The comparison is only asymptotic; at `ℓ = 0` the guard `max ℓ 1`
makes the two counts differ. See `remark_20_8_4_omegaBigO` for the corresponding algorithm-level
bound with `2 ≤ ω`. -/
theorem remark_20_8_4_fastArithmeticOmegaRefinement (lenq : ℕ) {ω : ℝ} (hω : 3 ≤ ω) :
    (fun ℓ : ℕ ↦ (b1Ops ℓ lenq : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ berlekampStage1Ops ℓ lenq ω) := sorry

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20
/-- A realized exponent for field-matrix multiplication, specified by
a single program and actual field-operation count. -/
def RealizesMatrixExponent (ω : ℝ) : Prop :=
  ∃ (code : FieldRAM.Program) (C : ℝ), 0 < C ∧
    ∀ (F : Type*) [Field F] (n : ℕ) (A B : Matrix (Fin n) (Fin n) F), 0 < n →
      Statements.DeterministicWithin code
        ⟨[n], ANTLocal.MatrixEncoding.entries A ++ ANTLocal.MatrixEncoding.entries B⟩
        (fun out ↦ out.naturals = [] ∧ out.fields = ANTLocal.MatrixEncoding.entries (A*B))
        (C*Real.rpow n ω)

theorem fast_berlekamp_matrix_exponent (ω : ℝ) (hω : 2 ≤ ω)
    (hmul : RealizesMatrixExponent ω) :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0 < f.natDegree → N ≤ f.natDegree →
        CountedRandomFieldRAM.Within code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f)
          (ENNReal.ofReal (C*(Real.rpow f.natDegree ω+
            Real.rpow f.natDegree (1+ε)*Nat.size (Fintype.card F)))) := by sorry

theorem fast_berlekamp_cubic :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0 < f.natDegree → N ≤ f.natDegree →
        CountedRandomFieldRAM.Within code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f)
          (ENNReal.ofReal (C*((f.natDegree:ℝ)^3+
            Real.rpow f.natDegree (1+ε)*Nat.size (Fintype.card F)))) := by sorry
end ANTLocal.Ch20
