/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_3_Stages

/-!
# Proposition 20.5.3: the staged partial factorization is maintained

Source entry labeled `Proposition 20.5.3` (the "basic splitting strategy" of §20.4.2 "Equal degree
factorization", Shoup, *A Computational Introduction to Number Theory and Algebra*).

The equal-degree factorization algorithm proceeds in stages. At any stage it holds a partial
factorization `f = ∏_{h ∈ H} h`, where `H` is a set of non-constant monic polynomials; initially
`H = {f}`. Each stage replaces a current factor `h ∈ H` by two non-trivial factors `h₁`,
`h₂` with `h = h₁ * h₂`, and the loop continues in this way until `|H| = r`.

The state owner `EdFComplexity.PartialFactorization F f` (carrier `H` plus the product, monic, and
non-constant conditions), the refinement relation `PartialFactorization.Refines`, the initial state
`PartialFactorization.initial`, and the stop condition `PartialFactorization.IsComplete r` live in
`Ch20.Proposition_20_5_3_Splitting`; the source-exact stage `PartialFactorization.Splits`, the
stage recurrence `PartialFactorization.Step`, and the run `PartialFactorization.SplitRun` live in
`Ch20.Proposition_20_5_3_Stages`. This file states the run invariant of the source's "at any
stage" assertion as three atomic clauses, one per independent conjunct.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

/-- Proposition 20.5.3 (1): at any stage of the equal-degree factorization algorithm — i.e. at any
state `P` reached from the initial state `H = {f}` by finitely many stages, each replacing a
current factor `h` by two factors `h₁`, `h₂` with `h = h₁ * h₂` — we have the partial
factorization `f = ∏_{h ∈ H} h`, namely `P.carrier.prod (fun g ↦ g) = f`. -/
theorem partialFactorization_invariant (F : Type u) [Field F] [DecidableEq F[X]] (f : F[X])
    {hf : f.Monic} {hd : f.natDegree ≠ 0} (P : PartialFactorization F f)
    (hP : PartialFactorization.SplitRun hf hd P) :
    P.carrier.prod (fun g ↦ g) = f :=
  PartialFactorization.splitRun_prod hf hd P hP

/-- Proposition 20.5.3 (2): at any stage of the equal-degree factorization algorithm the set `H` of
current factors consists of monic polynomials. -/
theorem partialFactorization_invariant_monic (F : Type u) [Field F] [DecidableEq F[X]]
    (f : F[X]) {hf : f.Monic} {hd : f.natDegree ≠ 0} (P : PartialFactorization F f)
    (hP : PartialFactorization.SplitRun hf hd P) :
    ∀ g ∈ P.carrier, g.Monic :=
  PartialFactorization.splitRun_monic hf hd P hP

/-- Proposition 20.5.3 (3): at any stage of the equal-degree factorization algorithm the set `H` of
current factors consists of non-constant polynomials. -/
theorem partialFactorization_invariant_nonconstant (F : Type u) [Field F] [DecidableEq F[X]]
    (f : F[X]) {hf : f.Monic} {hd : f.natDegree ≠ 0} (P : PartialFactorization F f)
    (hP : PartialFactorization.SplitRun hf hd P) :
    ∀ g ∈ P.carrier, g.natDegree ≠ 0 :=
  PartialFactorization.splitRun_nonconstant hf hd P hP

/-- Proposition 20.5.3 (4): the source's stop condition `|H| = r` for the staged loop, expressed by
the termination surface `PartialFactorization.IsComplete r`. -/
theorem partialFactorization_invariant_card {R : Type u} [CommRing R] {f : R[X]}
    (P : PartialFactorization R f) (r : ℕ) (hP : PartialFactorization.IsComplete r P) :
    P.carrier.card = r :=
  (PartialFactorization.isComplete_iff r P).mp hP

end EdFComplexity
