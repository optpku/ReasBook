/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_2_1

/-!
# Exercise 20.2.1: computing `φ` in `F[X]/(f)` (III)

Source entry for the pipeline item labeled `Exercise 20.2.1` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.2). Setup: `F` is finite, `f ∈ F[X]` is a monic
irreducible polynomial of degree `ℓ > 0`, `E := F[X]/(f) = F[ξ]` with `ξ := [X]_f`, and we are
given `α ∈ E` whose minimal polynomial `φ ∈ F[X]` over `F` we want to compute.

Here `E` is mathlib's `AdjoinRoot F f`, `ξ` is `AdjoinRoot.root f`, and `φ` is mathlib's
`minpoly F α`; no new owner or alias is introduced. The section's output is the value
`φ(ξ) ∈ E`, represented as `[g]_f` with `g := φ %ₘ f` of degree `< ℓ`: formula (20.1)
evaluated at `ξ` (the owner `MinimalPolynomialQuotient.exercise_20_2_4_aeval_root_minpoly_eq_prod_conjugates`
of `Ch20.Exercise_20_2_4`), the representative bridge `minpoly_eval_root_eq_modByMonic`, and the
degree clause of Theorem 19.15 for the exponent `k`. The generic minpoly and remainder facts,
including the recovery cases `g = φ` (when `k < ℓ`) and `g = φ - f` (when `k = ℓ`),
are reused from mathlib, `Ch20.Exercise_20_2_3`, `Ch20.Exercise_20_2_4`, and
`Ch20.Proposition_20_2_1`.
-/

open Polynomial

public section

namespace MinimalPolynomialQuotient

/- Exercise 20.2.1 (1): the value `φ(ξ)` in `E = F[X]/(f)`. Substituting `ξ := [X]_f` for `Y`
in formula (20.1) gives `φ(ξ) = ∏_{i < k} (ξ - α ^ (q ^ i))` with `k := (minpoly F α).natDegree`
and `q := Fintype.card F`; the factors are the Frobenius conjugates `σ ^ [i] α` in `E`. This is
the existing project owner from §20.2, reused here rather than restated. -/
#check @MinimalPolynomialQuotient.exercise_20_2_4_aeval_root_minpoly_eq_prod_conjugates

/-- Exercise 20.2.1 (2): the §20.2 representative step. The value `φ(ξ)` is represented as `[g]_f`
for `g := φ %ₘ f` of degree `< ℓ`; hence
`AdjoinRoot.modByMonicHom hf (aeval (root f) (minpoly F α)) = minpoly F α %ₘ f`. -/
theorem minpoly_eval_root_eq_modByMonic {F : Type u} [Field F] {f : F[X]}
    [Fact (Irreducible f)] (hf : f.Monic) (hℓ : 0 < f.natDegree) (α : AdjoinRoot f) :
    AdjoinRoot.modByMonicHom hf (aeval (AdjoinRoot.root f) (minpoly F α)) =
      minpoly F α %ₘ f :=
  sorry

/-- Exercise 20.2.1 (3) (Theorem 19.15, degree clause): over a finite field `F` of order `q`, for
`α ≠ 0` the degree `k := (minpoly F α).natDegree` is the least positive integer with
`σ ^ [k] α = α`, where `σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E` is the `q`-th power
map (`σ ^ [k] α = α ^ (q ^ k)`). The nonzero hypothesis is necessary: for `α = 1` every
positive iterate returns `α` while `(minpoly F α).natDegree = 1` only for a line. -/
theorem exists_leastFrobeniusExponent {F E : Type u} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] (α : E) (hα : α ≠ 0) :
    ∃ k : ℕ,
      0 < k ∧ ((FiniteField.frobeniusAlgEquivOfAlgebraic F E)^[k]) α = α ∧
        (minpoly F α).natDegree = k ∧
          ∀ j : ℕ, 0 < j → ((FiniteField.frobeniusAlgEquivOfAlgebraic F E)^[j]) α = α → k ≤ j :=
  sorry

/-- The q-power orbit characterization includes alpha=0, of degree one. -/
theorem exists_leastFrobeniusExponent_all {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] (α : E) :
    let k := (minpoly F α).natDegree
    0 < k ∧ α^(Fintype.card F^k)=α ∧
      ∀ j : ℕ, 0 < j → α^(Fintype.card F^j)=α → k≤j := by sorry
end MinimalPolynomialQuotient

end
