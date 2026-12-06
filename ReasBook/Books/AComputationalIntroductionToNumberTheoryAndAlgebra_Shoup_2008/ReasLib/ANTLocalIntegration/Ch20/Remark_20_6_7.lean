/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_6_3_RunningTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_4_Stage2Cost
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_6_5

/-!
# Remark 20.6.7: the expected running-time bound for Berlekamp's complete factoring algorithm

Statement entry for the pipeline item labeled `Remark 20.6.7` (Shoup, *A Computational Introduction
to Number Theory and Algebra*, §20.5 "Factoring polynomials: Berlekamp's algorithm", just after
Theorem 20.11). The passage observes that stacking the two stages of Berlekamp's algorithm yields a
complete factoring procedure with an easily estimated running time:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 560.


followed by the estimate (Theorem 20.12) that this algorithm uses an expected number of
`O (ℓ³ + ℓ² len (ℓ) len (q))` operations in `F`, where `ℓ` is the degree of the monic square-free
input, `len (q)` is the bit length of the field size `q = |F|`, and `len (ℓ)` is the bit length
of `ℓ`.

The composed count is built from the two concrete staged owners proved before this remark:

* Theorem 20.10 (Algorithm B1, Stage 1): `EdFComplexity.b1Ops ℓ lenq = ℓ³ + ℓ² · lenq`
  (`Ch20/Remark_20_6_3_RunningTime.lean`);
* Theorem 20.11 (Algorithm B2, Stage 2): `EdFComplexity.b2ExpectedOps ℓ lenr lenq =
  lenr · ℓ² · lenq`, an expected count
  (`Ch20/Theorem_20_6_4_Stage2Cost.lean`).

The remark's content is the sum `berlekampTotalOps (r) ℓ q = b1Ops ℓ (len q) +
b2ExpectedOps ℓ (len (r ℓ)) (len q)` and the observation that `len (r ℓ) ≤ len (ℓ)` turns the
Stage-2 factor `len (r) len (q)` into `len (ℓ) len (q)`. The bound is stated through
`Asymptotics.IsBigO` at `Filter.atTop` in the degree `ℓ` with the field size `q` fixed, the
chapter's convention for running-time estimates (`Ch20/Proposition_20_6_4.lean`,
`Ch20/Theorem_20_6_3.lean`), with `len` read through the bit length `Nat.size`.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- The expected number of operations in `F` used by Berlekamp's complete factoring algorithm on a
monic square-free input of degree `ℓ` over a finite field with `q` elements, with `r ℓ` distinct
irreducible factors: the sum of the Stage-1 count of Algorithm B1 and the expected Stage-2 count of
Algorithm B2, `b1Ops ℓ (len q) + b2ExpectedOps ℓ (len (r ℓ)) (len q)`, where `len = Nat.size`
is the bit length. -/
def berlekampTotalOps (r : ℕ → ℕ) (ℓ q : ℕ) : ℝ :=
  (b1Ops ℓ (Nat.size q) : ℝ) + (b2ExpectedOps ℓ (Nat.size (r ℓ)) (Nat.size q) : ℝ)

/-- Defining formula of the composed Berlekamp operation count:
`berlekampTotalOps r ℓ q = b1Ops ℓ (len q) + b2ExpectedOps ℓ (len (r ℓ)) (len q)`. -/
theorem berlekampTotalOps_def (r : ℕ → ℕ) (ℓ q : ℕ) :
    berlekampTotalOps r ℓ q =
      (b1Ops ℓ (Nat.size q) : ℝ) + (b2ExpectedOps ℓ (Nat.size (r ℓ)) (Nat.size q) : ℝ) :=
  sorry

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 560.







 -/
theorem berlekampTotalOps_isBigO (r : ℕ → ℕ) (q : ℕ)
    (hr : ∀ ℓ : ℕ, 2 ≤ ℓ → 2 ≤ r ℓ ∧ r ℓ ≤ ℓ) :
    (fun ℓ : ℕ ↦ berlekampTotalOps r ℓ q) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (Nat.size q : ℝ)) :=
  sorry

/-- Remark 20.6.7 (explicit-constant eventual form): for each fixed field size `q` there is a
constant `C` and a degree threshold `ℓ₀` such that
`berlekampTotalOps r ℓ q ≤ C · (ℓ³ + ℓ² · len (ℓ) · len (q))` for every `ℓ ≥ ℓ₀`, the
eventual-bound reading of the source's expected operation estimate
`O (ℓ³ + ℓ² len (ℓ) len (q))`. A uniform `∀ ℓ` bound is unavailable: with `r ℓ = ℓ` the count
carries a factor `len (ℓ)`. -/
theorem berlekampTotalOps_eventually_le (r : ℕ → ℕ) (q : ℕ)
    (hr : ∀ ℓ : ℕ, 2 ≤ ℓ → 2 ≤ r ℓ ∧ r ℓ ≤ ℓ) :
    ∃ C : ℝ, ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      berlekampTotalOps r ℓ q ≤
        C * ((ℓ : ℝ) ^ 3 + (ℓ : ℝ) ^ 2 * (Nat.size ℓ : ℝ) * (Nat.size q : ℝ)) :=
  sorry

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp
theorem complete_berlekamp_actual :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]),
        f.Monic → Squarefree f → 0 < f.natDegree →
        let ell := f.natDegree
        CountedRandomFieldRAM.LasVegasWithin code (polynomialInput [Fintype.card F] [f])
          (CompleteFactorization f)
          (C*(ell^3+ell^2*Nat.size ell*Nat.size (Fintype.card F))) (C*(ell+1)^2) :=
  theorem_20_6_5_berlekampExpectedCost_isBigO_counted
end ANTLocal.Ch20.Berlekamp
