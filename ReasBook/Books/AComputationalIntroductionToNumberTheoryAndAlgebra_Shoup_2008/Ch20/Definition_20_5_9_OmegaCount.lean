/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The irreducible-factor count `ω(h)` and the step count `S := Σₙ Σ_{h ∈ Hₙ} ω(h)²`

Reusable foundation for `Ch20/Definition_20_5_9.lean` (source Definition 20.5.9, inside §20.4.2
"Factoring polynomials: the Cantor–Zassenhaus algorithm", Shoup, *A Computational Introduction to
Number Theory and Algebra*).

The source, after the equal-degree splitting discussion in the proof of Theorem 20.7, defines:

For each polynomial `h` dividing `f`, `ω(h)` is the number of irreducible factors of `h`; the step
count (source "random variable")

`S := Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²`

sums the squares of these counts over the partial-factorization blocks `Hₙ` produced during the `L`
iterations of the main loop of Algorithm EDF (the blocks `h` are the partial factorizations
currently held by the algorithm, and `ω` counts their irreducible factors).

This module owns both quantities as concrete observable `ℕ`-valued data:

* `EdFComplexity.omegaFactors R h := (UniqueFactorizationMonoid.factors h).card` is the count
  `ω(h)` of irreducible factors, available over any `R[X]` with `R` a unique factorization domain
  (the source takes `R := F` a finite field). Its companion bundle gives the defining normal form
  (`omegaFactors_def`, `omegaFactors_eq_card_normalizedFactors`), multiplicativity
  (`omegaFactors_mul`, `omegaFactors_pow`), and the boundary characterizations
  (`omegaFactors_nonneg`, `omegaFactors_pos_iff`).
* `EdFComplexity.omegaSqSum R H := Σ_{h ∈ H} ω(h)²` is the source's inner sum over one block
  family, and `EdFComplexity.omegaStepCount R L H := Σ_{n : Fin L} omegaSqSum R (H n)` is the
  step count `S`, the outer `L`-fold sum over the run's block family `H : Fin L → Finset R[X]`.

The count is taken through `UniqueFactorizationMonoid.factors`, the irreducible-factor multiset,
which needs only `[CommMonoidWithZero R[X]] [UniqueFactorizationMonoid R[X]]` and hence fires for
`F[X]` with `F` a field via `Polynomial.uniqueFactorizationMonoid`; the bridge
`omegaFactors_eq_card_normalizedFactors` records the normalized-factorization view where a
`NormalizationMonoid R` is available.

The source's packaging of `S` as a "random variable" is expressed here through the explicit run
data `(L, H)` (the loop length and the block family), matching the deterministic-run convention of
the sibling `Ch20/Exercise_20_5_3_StepCount.lean`. `ω` and `S` are ℕ-valued counts (data in `Type`,
not `Prop`); no existential or `Classical.choice` witness packaging is used.
-/

open Polynomial UniqueFactorizationMonoid

public section

namespace EdFComplexity

/-- Definition 20.5.9: for each polynomial `h` dividing `f`, the count `ω(h)` of irreducible
factors of `h`, defined as the number of factors in the irreducible factorization of `h`. Since
`R[X]` is a unique factorization domain whenever `R` is, this is
`(UniqueFactorizationMonoid.factors h).card`. It is intended for nonzero `h` (in the source, the
divisors `h` of the monic positive-degree `f`); on `h = 0` this convention gives `0`, which does not
mean the source count of irreducible factors.

The coefficients live in any `CommRing R` that is an integral domain and a unique factorization
monoid (the source takes `R := F` a finite field, whose `F[X]` is a UFD); the count is observable
`ℕ`-valued data. -/
noncomputable def omegaFactors (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h : R[X]) : ℕ :=
  (UniqueFactorizationMonoid.factors h).card

/-- The defining formula of `ω`: `EdFComplexity.omegaFactors R h` is literally the cardinality of
the irreducible-factor multiset `UniqueFactorizationMonoid.factors h`. -/
theorem omegaFactors_def (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h : R[X]) :
    omegaFactors R h = (UniqueFactorizationMonoid.factors h).card :=
  sorry

/-- Alternate view of `ω` through the normalized irreducible factorization: when the coefficient
ring carries a `NormalizationMonoid` (so that `UniqueFactorizationMonoid.normalizedFactors` is
available) the normalized factor multiset has the same cardinality as `factors`, so
`EdFComplexity.omegaFactors R h = (UniqueFactorizationMonoid.normalizedFactors h).card`. -/
theorem omegaFactors_eq_card_normalizedFactors (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [NormalizationMonoid R] (h : R[X]) :
    omegaFactors R h = (UniqueFactorizationMonoid.normalizedFactors h).card :=
  sorry

/-- Multiplicativity of `ω` on nonzero factors: the irreducible-factor multiset of a product of
nonzero elements is the sum of the factor multisets, so `ω(h * k) = ω(h) + ω(k)`. This is
`ω(h) = Σᵢ ω(fᵢ)` for the equal-degree factorization `h = ∏ fᵢ` used throughout the proof of
Theorem 20.7. -/
theorem omegaFactors_mul (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h k : R[X]) (hh : h ≠ 0) (hk : k ≠ 0) :
    omegaFactors R (h * k) = omegaFactors R h + omegaFactors R k :=
  sorry

/-- Power law for `ω`: the irreducible-factor multiset of `h ^ n` is `n` copies of that of `h`, so
`ω(h ^ n) = n * ω(h)`. -/
theorem omegaFactors_pow (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h : R[X]) (n : ℕ) :
    omegaFactors R (h ^ n) = n * omegaFactors R h :=
  sorry

/-- The count `ω(h)` is a nonnegative integer (trivially, as an element of `ℕ`); this is the
boundary fact used when `ω(h)²` is compared with the operation counts of the analysis. -/
theorem omegaFactors_nonneg (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h : R[X]) :
    0 ≤ omegaFactors R h :=
  sorry

/-- The count `ω(h)` is positive exactly when `h` is a nonzero nonunit polynomial: `h = 0` and
`h` a unit have no irreducible factors, while every other polynomial has at least one. This is the
source's "for each polynomial `h` dividing `f`" case distinction (`f` monic of positive degree), so
that `ω(h) > 0` for the nonconstant divisors `h` involved in the analysis. -/
theorem omegaFactors_pos_iff (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (h : R[X]) :
    0 < omegaFactors R h ↔ h ≠ 0 ∧ ¬ IsUnit h :=
  sorry

/-- Definition 20.5.9: the inner sum `Σ_{h ∈ H} ω(h)²` of the step count `S`, summing the squares
of the irreducible-factor counts over one block family `H` (the set of divisors of `f` held at the
start of one iteration). This is the source's `Σ_{h ∈ Hₙ} ω(h)²` for a single iteration `n`. -/
noncomputable def omegaSqSum (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (H : Finset R[X]) : ℕ :=
  H.sum fun h => (omegaFactors R h) ^ 2

/-- Definition 20.5.9: the step count (source "random variable")

`S := Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²`,

the total of `ω(h)²` over the block family values `H n` of the `L` iterations of the main loop of
Algorithm EDF. The run data is the loop length `L` (indexed by `Fin L`) and the block family
`H : Fin L → Finset R[X]`, where `H n` is the source random variable `Hₙ` at the start of
iteration `n` (with `H 0 = {f}`). -/
noncomputable def omegaStepCount (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (L : ℕ) (H : Fin L → Finset R[X]) : ℕ :=
  ∑ n : Fin L, omegaSqSum R (H n)

/-- The defining formula of `S`: `EdFComplexity.omegaStepCount R L H` is literally the nested sum
`Σ_{n : Fin L} Σ_{h ∈ H n} ω(h)²`, the source's `Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²`. -/
theorem omegaStepCount_eq_sum (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (L : ℕ) (H : Fin L → Finset R[X]) :
    omegaStepCount R L H = ∑ n : Fin L, ∑ h ∈ H n, (omegaFactors R h) ^ 2 :=
  sorry

/-- The step count `S` is a nonnegative integer (trivially, as an element of `ℕ`); this supports the
`O(S k³ len q)` operation bound of the analysis. -/
theorem omegaStepCount_nonneg (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (L : ℕ) (H : Fin L → Finset R[X]) :
    0 ≤ omegaStepCount R L H :=
  sorry

/-- The single-iteration case (`L = 1`) of `S`: the step count of a run with one iteration and a
single block family `H` is just the inner sum `Σ_{h ∈ H} ω(h)²`. -/
theorem omegaStepCount_one_block (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (H : Finset R[X]) :
    omegaStepCount R 1 (fun _ => H) = omegaSqSum R H :=
  sorry

end EdFComplexity
