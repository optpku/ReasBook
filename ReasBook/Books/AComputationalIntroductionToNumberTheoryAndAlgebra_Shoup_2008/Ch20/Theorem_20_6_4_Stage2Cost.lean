/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Stage-2 expected cost of Algorithm B2 (Berlekamp), and its running-time bound

Reusable foundation for `Ch20/Theorem_20_6_4.lean` (source Theorem 20.11, §20.5
"Factoring polynomials: Berlekamp's algorithm", subsection "Stage 2: Splitting with a basis for
`B`"). The source records the expected running time of Algorithm B2:

> Theorem 20.11. Algorithm B2 uses an expected number of `O (len (r) ℓ² len (q))` operations in `F`.

Here `ℓ` is the degree of the monic square-free input `f`, `r` is the number of distinct
irreducible factors of `f`, and `len (q)` is the bit length of the field size `q = |F|`. The proof
multiplies the per-iteration cost `O (ℓ² len (q))` (the paragraph preceding the theorem, owned
here in `Ch20/Proposition_20_5_12.lean` as `EdFComplexity.iterationCost_isBigO`) by the expected
number `O (len (r))` of main-loop iterations.

The concrete expected number of `F`-operations used by Stage 2 is owned here as the `ℕ`-valued
function `b2ExpectedOps ℓ lenr lenq := lenr * ℓ^2 * lenq`, with its definitional and asymptotic
companions. This mirrors the Stage-1 cost owner `EdFComplexity.b1Ops` of
`Ch20/Remark_20_6_3_RunningTime.lean`, and it is the datum consumed by the Stage-2 hypothesis `hB2`
of `Ch20/Remark_20_6_7.lean`.
-/

open Filter Asymptotics
open Polynomial

public section

namespace EdFComplexity

universe u

/-- The expected number of operations in `F` used by Algorithm B2's Stage 2 on a monic square-free
input of degree `ℓ` with `r` distinct irreducible factors, where `lenq` is the bit length of the
field size `q = |F|`: `lenr · ℓ² · lenq` operations. This is the source's Theorem 20.11 count
`O (len (r) ℓ² len (q))` written with the concrete leading factors — the bit length `lenr = len (r)`
of the factor count times the `ℓ² · lenq` per-iteration cost (owned by
`EdFComplexity.iterationCost`). -/
def b2ExpectedOps (ℓ lenr lenq : ℕ) : ℕ :=
  lenr * ℓ ^ 2 * lenq

/-- The defining formula of the Stage-2 expected operation count:
`b2ExpectedOps ℓ lenr lenq = lenr * ℓ^2 * lenq`. -/
theorem b2ExpectedOps_def (ℓ lenr lenq : ℕ) :
    b2ExpectedOps ℓ lenr lenq = lenr * ℓ ^ 2 * lenq :=
  sorry

/-- Nonnegativity of the Stage-2 expected operation count in `F`. -/
theorem b2ExpectedOps_nonneg (ℓ lenr lenq : ℕ) :
    0 ≤ b2ExpectedOps ℓ lenr lenq :=
  sorry

/-- The asymptotic (`∃ C`) form of Theorem 20.11: there is a constant `C` with
`b2ExpectedOps ℓ lenr lenq ≤ C · (lenr · ℓ² · lenq)` for all `ℓ, lenr, lenq`, the
concrete-constant reading of "Algorithm B2 uses an expected number of
`O (len (r) ℓ² len (q))` operations in `F`" for downstream numeric use. -/
theorem b2ExpectedOps_le :
    ∃ C : ℝ, ∀ ℓ lenr lenq : ℕ,
      (b2ExpectedOps ℓ lenr lenq : ℝ) ≤ C * ((lenr : ℝ) * (ℓ : ℝ) ^ 2 * (lenq : ℝ)) :=
  sorry

/-- Theorem 20.11 at `Filter.atTop` (the chapter's running-time convention, as in
`Ch20/Proposition_20_5_12.lean`): the Stage-2 expected operation count
`b2ExpectedOps ℓ lenr lenq` in `F`, viewed as a function of the degree `ℓ` with the factor-count
and field-size logarithms `lenr`, `lenq` fixed, is `=O[atTop]` of `lenr · ℓ² · lenq` as
`ℓ → ∞`. -/
theorem b2ExpectedOps_isBigO (lenr lenq : ℕ) :
    (fun ℓ : ℕ ↦ (b2ExpectedOps ℓ lenr lenq : ℝ)) =O[Filter.atTop]
      (fun ℓ : ℕ ↦ (lenr : ℝ) * (ℓ : ℝ) ^ 2 * (lenq : ℝ)) :=
  sorry

/-- The explicit-constant (`IsBigOWith`) anchor of Theorem 20.11: there is a positive constant
`C` with `b2ExpectedOps ℓ lenr lenq ≤ C · (lenr · ℓ² · lenq)` for all `ℓ, lenr, lenq`, the
concrete-constant companion of `b2ExpectedOps_isBigO`, mirroring the `∃ C`/`IsBigOWith` pair of
`Ch10/Proposition_10_3_6.lean`. -/
theorem b2ExpectedOps_isBigOWith (lenr lenq : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Asymptotics.IsBigOWith C Filter.atTop
      (fun ℓ : ℕ ↦ (b2ExpectedOps ℓ lenr lenq : ℝ))
      (fun ℓ : ℕ ↦ (lenr : ℝ) * (ℓ : ℝ) ^ 2 * (lenq : ℝ)) :=
  sorry

/-- The number `r` of distinct irreducible factors of the source input `f`, as in Theorem 20.11:
the cardinality of the set of monic irreducible divisors of `f`. -/
noncomputable def distinctIrreducibleFactorCount {F : Type u} [Field F] (f : F[X]) : ℕ :=
  Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g ∣ f}

/-- The source input contract of Algorithm B2: `f` is monic, square-free, and of degree `ℓ`; `r`
is the number of its distinct monic irreducible factors, and `q = |F|` is the field size whose bit
length `len (q)` appears in Theorem 20.11. -/
def IsB2Input {F : Type u} [Field F] (f : F[X]) (ℓ r q : ℕ) : Prop :=
  f.Monic ∧ Squarefree f ∧ f.natDegree = ℓ ∧
    r = distinctIrreducibleFactorCount f ∧ q = Nat.card F

/-- Specification of the source input contract `IsB2Input`: `f` is monic, square-free, of degree
`ℓ`, with `r` distinct irreducible factors and field size `q`. The field type `F` is implicit in
the source contract `IsB2Input f ℓ r q` and is recovered by elaboration. -/
theorem isB2Input_iff {F : Type u} [Field F] (f : F[X]) (ℓ r q : ℕ) :
    IsB2Input f ℓ r q ↔
      f.Monic ∧ Squarefree f ∧ f.natDegree = ℓ ∧
        r = distinctIrreducibleFactorCount f ∧ q = Nat.card F :=
  sorry

/-- Elimination form of `IsB2Input`, exposing all source conditions at once. -/
theorem mem_isB2Input {F : Type u} [Field F] (f : F[X]) (ℓ r q : ℕ)
    (h : IsB2Input f ℓ r q) :
    f.Monic ∧ Squarefree f ∧ f.natDegree = ℓ ∧
      r = distinctIrreducibleFactorCount f ∧ q = Nat.card F :=
  sorry

end EdFComplexity
