/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_1_InputModel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_3_Search
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.SmoothNumbers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFAlgebra

/-!
# Exercise 15.3.3: Stage 1 of Algorithm SEF, relation collection by randomized search

Shoup, §15.3 *An algorithm for factoring integers*. The exercise describes the simplified first
stage of Algorithm SEF. Fix the primes `p₁, …, p_k` up to the smoothness parameter `y` and put
`πᵢ := [pᵢ]ₙ ∈ Zₙ*`. Stage 1 looks for relations

> `αᵢ² = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`   (15.6)

for `i = 1, …, k + 1`, with `eᵢⱼ ∈ ℤ` and `αᵢ ∈ Zₙ*`. Each relation is obtained by randomized
search: sample `αᵢ ∈ Zₙ*` at random, square it, and trial-divide `mᵢ := rep(αᵢ²)` by the primes
`p₁, …, p_k`; a successful factorization `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}` yields relation (15.6), and
otherwise one keeps trying.

Translation. The search state before trial division is the concrete residue
`mᵢ := rep(αᵢ²) = searchValue αᵢ`, owned by the foundation module. The relation itself is carried by
the `ZMod n` equality `∏ⱼ (πⱼ) ^ (eᵢⱼ) = αᵢ ^ 2` of the source's displayed relation (15.6), with
the exponents `eᵢⱼ` read off the prime factorization of `rep(αᵢ²)`, and `πⱼ = primeUnit n (pⱼ)`. The
clauses below are the source's independent statements: the relation (15.6) recovered as an equality
in `ZMod n` (1), successful trial division with the read-off exponents (2), the failure branch (3),
the trial-division reconstruction `mᵢ = ∏ⱼ pⱼ^{eᵢⱼ}` (4), and the collected `k + 1` relations (5).
-/

public section

namespace Ch15

/-- Bridge for relation (15.6): the prime unit `πⱼ = [pⱼ]ₙ` used in `relationProduct` is the
residue of `pⱼ` in `ZMod n`. -/
theorem relation_primeUnit_coe {n y : ℕ} (P : SmoothPrimeFamily n y) (j : Fin P.k) :
    (P.primeUnit j : ZMod n) = (P.primes j : ZMod n) :=
  P.primeUnit_coe j

/-- The trial-division reading: the exponents `eᵢⱼ` read off relation (15.6)
for the sampled unit `αᵢ` are exactly the multiplicities `rep(αᵢ²).factorization pⱼ` of the primes
`pⱼ` in `mᵢ = rep(αᵢ²)`, provided `mᵢ` is smooth over the family and some exponents reconstruct
`mᵢ`. -/
theorem exponents_eq_searchValue {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (hn : 1 < n) (hm : SmoothOver (List.ofFn P.primes) (searchValue α)) {e : Fin P.k → ℕ}
    (h : (∏ j, (P.primes j) ^ (e j)) = searchValue α) :
    e = fun j ↦ (searchValue α).factorization (P.primes j) :=
  exponents_eq_of_reconstruction P (searchValue_pos_of_one_lt hn α) hm h

/-- The search value is the representative of the square:
`mᵢ := rep(αᵢ²) = ((αᵢ : ZMod n) ^ 2).val`. -/
theorem searchValue_eq_rep_sq {n : ℕ} (α : (ZMod n)ˣ) :
    searchValue α = ((α : ZMod n) ^ 2).val :=
  searchValue_def α

/-- Exercise 15.3.3 (1), relation (15.6) from a successful trial division: if trial division of
`mᵢ = rep(αᵢ²)` by the primes `p₁, …, p_k` succeeds with the read-off exponents
`eᵢⱼ = rep(αᵢ²).factorization pⱼ`, the reconstruction `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}` yields the
relation `αᵢ² = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}` in `Zₙ*`, with `πⱼ := [pⱼ]ₙ` and `eᵢⱼ ∈ ℕ`. -/
theorem trialDivision_relation {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (T : TrialDivision P α) (he : T.e = sampledExponents P α) :
    relationProduct P (fun j ↦ (T.e j : ℤ)) = α ^ 2 :=
  sorry

/-- Exercise 15.3.3 (2), successful trial division with the read-off exponents: for `1 < n` and a
sampled unit `αᵢ ∈ Zₙ*` whose `mᵢ = rep(αᵢ²)` is smooth over `p₁, …, p_k`, trial division succeeds
with exponents `eᵢⱼ = rep(αᵢ²).factorization pⱼ`; conversely such a trial division with the
factorization exponents forces `mᵢ` to be smooth over the family. -/
theorem trialDivision_relation_iff_smoothOver {n y : ℕ} (P : SmoothPrimeFamily n y)
    {α : (ZMod n)ˣ} (hn : 1 < n) :
    (∃ T : TrialDivision P α, T.e = sampledExponents P α) ↔
      SmoothOver (List.ofFn P.primes) (searchValue α) :=
  sorry

/-- Exercise 15.3.3 (3), the "if not, we just keep trying" branch: a sampled unit `αᵢ ∈ Zₙ*` whose
`mᵢ = rep(αᵢ²)` is not smooth over `p₁, …, p_k` fails trial division, and conversely failure of
trial division means `mᵢ` is not smooth over the family (so the algorithm resamples). -/
theorem trialFailure_iff_not_smooth {n y : ℕ} (P : SmoothPrimeFamily n y) {α : (ZMod n)ˣ}
    (hn : 1 < n) : TrialFailure P α ↔ ¬ SmoothOver (List.ofFn P.primes) (searchValue α) :=
  sorry

/-- Exercise 15.3.3 (4), the trial-division reading of the exponents: for `1 < n`, a sampled unit
`αᵢ ∈ Zₙ*`, and `mᵢ = rep(αᵢ²)` smooth over `p₁, …, p_k`, the read-off exponents
`eᵢⱼ = rep(αᵢ²).factorization pⱼ` reproduce the source display `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}`. -/
theorem sampledExponents_searchValue {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (hn : 1 < n) (hm : SmoothOver (List.ofFn P.primes) (searchValue α)) :
    (∏ j, (P.primes j) ^ (sampledExponents P α j)) = searchValue α :=
  sorry

-- Exercise 15.3.3 (5), the collected relations (15.6): for sampled units `α₁, …, α_{k+1} ∈ Zₙ*`
-- whose trial divisions succeed, the `i`-th relation of the `k + 1`-indexed Stage-1 collection is
-- `αᵢ² = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}` in `Zₙ*`. This is the canonical declaration
-- `Ch15.searchedRelations_relation` of the search foundation module, reused directly.
#check @Ch15.searchedRelations_relation

end Ch15

end

-- Canonical owners reused from mathlib and the item-local foundation module: the unit group of
-- `ZMod n` together with its `ZMod.val` representative, the `y`-smoothness vocabulary, the
-- multiplicity owner `Nat.factorization`, and the stages of the Stage-1 relation search.
#check @ZMod.val
#check @ZMod.unitOfCoprime
#check @ZMod.val_coe_unit_coprime
#check @Nat.factorization
#check @Nat.mem_smoothNumbers
#check @Ch15.SmoothOver
#check @Ch15.smoothOver_iff
#check @Ch15.exponents
#check @Ch15.exponents_eq_map
#check @Ch15.primeUnit
#check @Ch15.searchValue
#check @Ch15.searchValue_def
#check @Ch15.SmoothPrimeFamily
#check @Ch15.SmoothPrimeFamily.primeUnit
#check @Ch15.SmoothPrimeFamily.primeUnit_coe
#check @Ch15.SmoothPrimeFamily.mem_primes
#check @Ch15.relationProduct
#check @Ch15.relationProduct_def
#check @Ch15.SefRelation
#check @Ch15.TrialDivision
#check @Ch15.TrialFailure
#check @Ch15.trialFailure_iff
#check @Ch15.trialOutcome
#check @Ch15.trialOutcome_success_iff
#check @Ch15.trialOutcome_retry_iff
#check @Ch15.searchValue_pos
#check @Ch15.TrialDivision.toRelation
#check @Ch15.TrialDivision.reconstruction_relation
#check @Ch15.TrialDivision.toRelation_alpha
#check @Ch15.TrialDivision.toRelation_e
#check @Ch15.TrialDivision.toRelation_relation
#check @Ch15.prime_dvd_searchValue_of_factorization_pos
#check @Ch15.searchValue_ne_zero
#check @Ch15.SefRelations
#check @Ch15.SefRelations.relation
#check @Ch15.exponents_eq_of_reconstruction
#check @Ch15.relation_primeUnit_coe
#check @Ch15.exponents_eq_searchValue
#check @Ch15.searchValue_eq_rep_sq
#check @Ch15.trialDivision_relation
#check @Ch15.trialDivision_relation_iff_smoothOver
#check @Ch15.trialFailure_iff
#check @Ch15.trialDivision_relation
#check @Ch15.trialFailure_iff_not_smooth
#check @Ch15.sampledExponents_searchValue
#check @Ch15.prod_of_exponent_support
#check @Ch15.searchValue_eq_prod_factorization
#check @Ch15.sampledExponents
#check @Ch15.trialDivision_relation
#check @Ch15.trialDivision_relation_iff_smoothOver
#check @Ch15.trialFailure_iff_not_smooth
#check @Ch15.sampledExponents_searchValue
#check @Ch15.sampledExponents_apply
#check @Ch15.searchedSample
#check @Ch15.searchedSample_relation
#check @Ch15.searchedSample_alpha
#check @Ch15.searchedRelations

public section
open scoped ENNReal
namespace Ch15
open AntStatements.Ch15

/-- Each successful trial is an independent uniform root accepted on the actual square criterion. -/
noncomputable def simplifiedSEFSearchLaw (n y : ℕ) [NeZero n] (hn : 1 < n) :
    PMF (Fin ((sourceSEFFactorBase y).card + 1) → (ℕ × (ZMod n)ˣ)) :=
  sourceSEFProductLaw _ fun _ =>
    AntStatements.Ch9.sourceRejectionLaw (PMF.uniformOfFintype ((ZMod n)ˣ))
      {α | α ^ 2 ∈ sourceSEFSmoothUnits n y} (by sorry)

theorem simplifiedSEFSearchLaw_valid_relations (n y : ℕ) [NeZero n] (hn : 1 < n)
    (o : Fin ((sourceSEFFactorBase y).card + 1) → (ℕ × (ZMod n)ˣ))
    (ho : o ∈ (simplifiedSEFSearchLaw n y hn).support) :
    ∀ i, 0 < (o i).1 ∧ sourceSEFSmooth y (((o i).2 : ZMod n) ^ 2).val ∧
      (∏ p ∈ sourceSEFFactorBase y,
        p ^ ((((o i).2 : ZMod n) ^ 2).val.factorization p)) =
        (((o i).2 : ZMod n) ^ 2).val := by sorry

end Ch15
end
