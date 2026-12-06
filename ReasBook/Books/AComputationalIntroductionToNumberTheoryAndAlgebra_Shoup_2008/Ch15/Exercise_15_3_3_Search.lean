/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_3_Relation

/-!
# Exercise 15.3.3 (foundation): the Stage-1 search step and the `k + 1` relation collection

Reusable API for the randomized search of Shoup, §15.3, Exercise 15.3.3: given the prime family
`p₁, …, p_k` up to `y` and a sampled unit `αᵢ ∈ Zₙ*`, read off the trial-division exponents
`eᵢⱼ = rep(αᵢ²).factorization pⱼ`, turn a successful trial division of `mᵢ = rep(αᵢ²)` into
relation (15.6), and collect the `k + 1` searched relations as `SefRelations P`. This module is
imported by the source-facing item file and by the later stages of Algorithm SEF.
-/

public section

namespace Ch15

/-- The exponent vector read off a search value over the prime family: for a sampled unit `αᵢ` the
Stage-1 trial division reads `eᵢⱼ = rep(αᵢ²).factorization pⱼ`. -/
noncomputable def sampledExponents {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) : Fin P.k → ℕ := fun j ↦ (searchValue α).factorization (P.primes j)

/-- Defining companion for `sampledExponents`: the `j`-th coordinate is the multiplicity of `pⱼ` in
the search value `rep(α²)`. -/
theorem sampledExponents_apply {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (j : Fin P.k) : sampledExponents P α j = (searchValue α).factorization (P.primes j) :=
  sorry

/-- Exercise 15.3.3, the search step on a sampled unit `αᵢ`: a successful trial division of
`mᵢ = rep(αᵢ²)` over the primes `p₁, …, p_k` yields relation (15.6) with the factorization
exponents `eᵢⱼ = rep(αᵢ²).factorization pⱼ`. -/
noncomputable def searchedSample {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (T : TrialDivision P α) :
    SefRelation P :=
  { α := α
    e := sampledExponents P α
    relation := T.reconstruction_relation P α }

/-- Companion for `searchedSample`: the sampled unit of the searched relation is the input unit. -/
theorem searchedSample_alpha {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (T : TrialDivision P α) :
    (searchedSample P α T).α = α :=
  sorry

/-- Companion for `searchedSample`: the exponents of the searched relation are the factorization
multiplicities `rep(α²).factorization pⱼ`. -/
theorem searchedSample_e {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (T : TrialDivision P α) :
    (searchedSample P α T).e = sampledExponents P α :=
  sorry

/-- Companion for `searchedSample`: a successful search step yields relation (15.6),
`π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k} = αᵢ ^ 2` in `Zₙ*`. -/
theorem searchedSample_relation {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (T : TrialDivision P α) :
    relationProduct P (fun j ↦ (sampledExponents P α j : ℤ)) = α ^ 2 :=
  T.reconstruction_relation P α

/-- Exercise 15.3.3, the Stage-1 collection: for sampled units `α₁, …, α_{k+1} ∈ Zₙ*` whose trial
divisions succeed, Stage 1 records the relation (15.6) obtained from each, as the `k + 1`-indexed
family of `SefRelation`s. -/
noncomputable def searchedRelations {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : Fin (P.k + 1) → (ZMod n)ˣ) (T : ∀ i, TrialDivision P (α i)) :
    SefRelations P where
  rel i := searchedSample P (α i) (T i)

/-- A search value that is smooth over the prime family is reconstructible by the factorization
exponents: for `1 < n` and a `P.primes`-smooth `mᵢ = rep(αᵢ²)`, the exponents
`eᵢⱼ = rep(αᵢ²).factorization pⱼ` satisfy the source display `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}`. -/
theorem searchValue_eq_prod_factorization {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (hn : 1 < n) (hm : SmoothOver (List.ofFn P.primes) (searchValue α)) :
    (∏ j, (P.primes j) ^ ((searchValue α).factorization (P.primes j))) = searchValue α :=
  sorry

/-- Companion for `searchedRelations`: the `i`-th collected relation is the searched relation of the
`i`-th sampled unit. -/
theorem searchedRelations_rel_apply {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : Fin (P.k + 1) → (ZMod n)ˣ) (T : ∀ i, TrialDivision P (α i))
    (i : Fin (P.k + 1)) :
    (searchedRelations P α T).rel i = searchedSample P (α i) (T i) :=
  sorry

/-- Exercise 15.3.3, relation (15.6) for the collection: the `i`-th recorded relation is
`π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k} = αᵢ ^ 2` in `Zₙ*`, with `αᵢ` the `i`-th sampled unit. -/
theorem searchedRelations_relation {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : Fin (P.k + 1) → (ZMod n)ˣ) (T : ∀ i, TrialDivision P (α i))
    (i : Fin (P.k + 1)) :
    relationProduct P (fun j ↦ ((((searchedRelations P α T).rel i).e j) : ℤ)) =
      ((searchedRelations P α T).rel i).α ^ 2 :=
  ((searchedRelations P α T).rel i).relation

end Ch15

end
