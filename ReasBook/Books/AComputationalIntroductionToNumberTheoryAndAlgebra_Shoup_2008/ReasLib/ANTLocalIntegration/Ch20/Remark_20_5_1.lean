/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_4_Ddf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_5_1

/-!
# Remark 20.5.1: Algorithm DDF (distinct degree factorization)

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.4.1). On input
`f ∈ F[X]` monic and square-free of degree `ℓ > 0`, Algorithm DDF

> initialize an empty list `L`; `h ← X mod f`; `k ← 0`
> while `f ≠ 1` do
>   `h ← h^q mod f`; `k ← k + 1`; `g ← gcd(h - X, f)`;
>   if `g ≠ 1` then append `(g, k)` to `L`; `f ← f / g`; `h ← h mod f`
> output `L`

The reusable one-iteration API `DdfState`/`ddfStep`/`ddfGcd` lives in
`Ch20.Exercise_20_5_4_Ddf`; the whole computation (`DdfLoop`, `ddfStepMod`, `ddfInit`, `ddfRun`,
`ddfLoopLength`, `ddfFactorList`) lives in `Ch20.Remark_20_5_1_DdfLoop`. This file exposes the
source-facing statements.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]

-- Remark 20.5.1 (main-loop state and single iteration, canonical reuse)
#check DdfState
#check DdfState.ofData
#check ddfGcd
#check ddfStep
#check ddfStep_fst
#check ddfStep_snd
#check ddfStep_k

/-- Remark 20.5.1 (input): Algorithm DDF takes a monic square-free polynomial `f ∈ F[X]` of degree
`ℓ > 0`, bundled with its side conditions as a `DdfLoop`. -/
def remark_20_5_1_input (f : F[X]) (hf : f.Monic) (hsf : Squarefree f) (hdeg : 0 < f.natDegree) :
    DdfLoop F :=
  DdfLoop.ofData f hf hsf hdeg

/-- Remark 20.5.1 (initialization): Algorithm DDF starts from the empty list `L`,
`h := X mod f`, and `k := 0`, with `f` the input. -/
theorem remark_20_5_1_ddf_init (D : DdfLoop F) :
    ddfInit D = ⟨D.f, [], X %ₘ D.f, 0⟩ :=
  sorry

/-- Remark 20.5.1 (1) (loop body, `g = 1` branch): if `g := gcd(h - X, f) = 1` then the iteration
only performs `h ← h^q mod f` and `k ← k + 1`, leaving `f` and `L` unchanged. -/
theorem remark_20_5_1_ddf_step_one (q : Nat) (s : DdfState F) (hg : ddfGcdMod q s = 1) :
    ddfStepMod q s = ⟨s.f, s.L, (s.h ^ q) %ₘ s.f, s.k + 1⟩ :=
  sorry

/-- Remark 20.5.1 (2) (loop body, `g ≠ 1` branch): if `g := gcd(h - X, f) ≠ 1` then the
iteration performs `h ← h^q mod f`, `k ← k + 1`, appends `(g, k + 1)` to `L`, sets
`f ← f / g`, and reduces `h` modulo `f / g`. -/
theorem remark_20_5_1_ddf_step_ne_one (q : Nat) (s : DdfState F) (hg : ddfGcdMod q s ≠ 1) :
    ddfStepMod q s =
      ⟨s.f / ddfGcdMod q s, s.L ++ [(ddfGcdMod q s, s.k + 1)],
        ((s.h ^ q) %ₘ s.f) %ₘ (s.f / ddfGcdMod q s), s.k + 1⟩ :=
  sorry

/-- Remark 20.5.1 (output): the output `L` of Algorithm DDF on a finite field of size
`q := Fintype.card F` is the list of pairs `(g, k)` accumulated by the main loop, read off the final
state after `ddfLoopLength D` iterations. -/
noncomputable def remark_20_5_1_ddfFactors [Fintype F] (D : DdfLoop F) : List (F[X] × Nat) :=
  ddfFactorList (Fintype.card F) D

/-- Remark 20.5.1 (output companion): the output list is the `L` component of the final state of
the run with exponent `q = |F|`. -/
theorem remark_20_5_1_ddfFactors_def [Fintype F] (D : DdfLoop F) :
    remark_20_5_1_ddfFactors D =
      (ddfRun (Fintype.card F) D (ddfLoopLength (Fintype.card F) D)).L :=
  sorry

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Ch20
namespace EdFComplexity
theorem ddf_source_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F[X]]
    (D : DdfLoop F) :
    let q := Fintype.card F
    let n := ddfLoopLength q D
    (ddfRun q D n).f = 1 ∧ n ≤ D.f.natDegree ∧
      (∀ i < n, (ddfRun q D i).f ≠ 1) ∧
      distinctDegreeDecomposition D.f (ddfFactorList q D) := by sorry
end EdFComplexity
