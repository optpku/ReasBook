/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_3_2_Modification

public import Mathlib.Data.ZMod.Units

/-!
# Exercise 15.3.8 (foundation): the stages of Algorithm SEF with shifted relations

Shoup, §15.3 *An algorithm for factoring integers*, Exercise 15.3.8 asks for Algorithm SEF in full:
Stage 1 collects `k + 2` shifted relations `αᵢ² δ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}` against one shared
`δ ∈ Zₙ*` (Remark 15.3.2), Stage 2 appends the coordinate `1` to each exponent vector,
`vᵢ = (eᵢ₁, …, eᵢ_k, 1) ∈ ℤ^{k+1}`, applies Gaussian elimination over `ℤ₂` to obtain a nonzero
binary coefficient vector `c` with `∑ᵢ cᵢ vᵢ ∈ 2ℤ^{k+1}`, and then sets

> `α := ∏ᵢ αᵢ^{cᵢ}`,   `β := π₁^{e₁/2} ⋯ π_k^{e_k/2} δ^{-e_{k+1}/2}`,   `γ := α / β`

with `(e₁, …, e_{k+1}) := ∑ᵢ cᵢ vᵢ`. The output is `"failure"` if `γ = ±1` and
`gcd(rep(γ - 1), n)` otherwise, where `rep` is the representative in `{0, …, n - 1}`.

Translation. A successful Stage-1 step is packaged as `SefShiftedWitness`: the sampled unit `α`, the
trial-division value `m = rep(α² δ)`, its prime exponents `e`, the y-smoothness `relation` of
Remark 15.3.2, and the search-value equality `m_eq`. The Stage-2 data are the binary coefficients
`c` together with the dependence proof `hc : ∑ᵢ cᵢ v̄ᵢ = 0` in `(ZMod 2)^{k+1}`, i.e. the source's
`∑ᵢ cᵢ vᵢ ∈ 2ℤ^{k+1}`. The Stage-2 assembly is `sefShiftedStage2`, the candidate factor is
`sefShiftedFactor γ = gcd(rep(γ - 1), n)`, and `SefShiftedOutcome` stores the coefficients, `α`,
`β`, `γ`; the factor is read off `γ` itself and the run branches on `γ = ±1`.
-/

public section

namespace Ch15

open scoped Classical in
/-- The Stage-2 exponent vector `v := (e₁, …, eₖ, 1)` of exponent data `e` for the first `k`
coordinates, with the appended final coordinate `1` that records `δ` in the shifted relations. -/
def ExponentVector (k : ℕ) (e : Fin k → ℤ) : Fin (k + 1) → ℤ :=
  fun j ↦ if h : (j : ℕ) < k then e ⟨j, h⟩ else 1

/-- Defining companion for `ExponentVector`: the first `k` coordinates are `e`, the last is `1`. -/
theorem ExponentVector_apply (k : ℕ) (e : Fin k → ℤ) (j : Fin (k + 1)) :
    ExponentVector k e j = if h : (j : ℕ) < k then e ⟨j, h⟩ else 1 :=
  sorry

/-- A successful Stage-1 step of Algorithm SEF: a sampled unit `α ∈ Zₙ*`, the search value
`m = rep(α² δ)` read by trial division, the exponents `e` of `m` over `primes`, and the
certificate that trial division succeeded (`relation`: `m` is `primes`-smooth, so
`m = p₁^{e₁} ⋯ p_k^{e_k}` and `∏ⱼ π(pⱼ)^{eⱼ} = α² δ` by Remark 15.3.2). The shift `δ` is shared by
all witnesses of one Stage-1 run. -/
structure SefShiftedWitness {n : ℕ} (primes : List ℕ) (δ : (ZMod n)ˣ) where
  /-- The sampled unit `α ∈ Zₙ*`. -/
  α : (ZMod n)ˣ
  /-- The search value `m = rep(α² δ)` fed to trial division. -/
  m : ℕ
  /-- The trial-division equality `m = rep(α² δ)`. -/
  m_eq : m = shiftedSearchValue α δ
  /-- The exponents `eⱼ = m.factorization pⱼ` of the primes `pⱼ` in `m`. -/
  e : Fin primes.length → ℕ
  /-- The Stage-1 test that `m` is `y`-smooth, i.e. `m = p₁^{e₁} ⋯ p_k^{e_k}`. -/
  relation : ShiftedRelation primes α δ

/-- Construction of a Stage-1 witness from a sampled unit whose shifted representative passed
trial division, reading the exponents off the factorization of `rep(α² δ)`. -/
def SefShiftedWitness.of {n : ℕ} (primes : List ℕ) (δ : (ZMod n)ˣ) (α : (ZMod n)ˣ)
    (h : ShiftedRelation primes α δ) : SefShiftedWitness primes δ where
  α := α
  m := shiftedSearchValue α δ
  m_eq := rfl
  e := fun j ↦ (shiftedSearchValue α δ).factorization (primes.get j)
  relation := h

/-- The search value of a witness really is `rep(α² δ)`. -/
theorem SefShiftedWitness.m_eq_shiftedSearchValue {n : ℕ} {primes : List ℕ} {δ : (ZMod n)ˣ}
    (W : SefShiftedWitness primes δ) : W.m = shiftedSearchValue W.α δ :=
  sorry

/-- The trial-division exponents reconstruct the search value of a witness,
`m = p₁^{e₁} ⋯ p_k^{e_k}`, i.e. the source's display for `rep(αᵢ² δ)`. -/
theorem SefShiftedWitness.factorization_eq {n : ℕ} (hn : 1 < n) {primes : List ℕ}
    {δ : (ZMod n)ˣ} (W : SefShiftedWitness primes δ) :
    W.m = (primes.map (fun p ↦ p ^ W.m.factorization p)).prod ∧
      W.m = (Finset.univ.prod (fun j : Fin primes.length ↦ primes.get j ^ W.e j)) :=
  sorry

/-- The multiplicative content of a Stage-1 witness in `ZMod n`: for units `π` attached to the prime
family, `∏ⱼ π(pⱼ)^{eⱼ} = α² δ`, the reconstruction stage of `relation_shifted_eq_of_smooth`. -/
theorem SefShiftedWitness.prod_relation {n : ℕ} {primes : List ℕ} (π : ℕ → (ZMod n)ˣ)
    (hπ : ∀ p ∈ primes, (π p : ZMod n) = (p : ZMod n)) {δ : (ZMod n)ˣ}
    (W : SefShiftedWitness primes δ) :
    (∏ j, π (primes.get j) ^ (W.e j : ℤ)) = W.α ^ 2 * δ :=
  sorry

/-- The source's `α := ∏ᵢ αᵢ^{cᵢ}` for the Stage-1 units and binary coefficients `c`. -/
noncomputable def sefShiftedAlpha {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (αs : ι → (ZMod n)ˣ) (c : ι → ZMod 2) : (ZMod n)ˣ :=
  ∏ i, αs i ^ (c i).val

/-- Defining companion for `sefShiftedAlpha`. -/
theorem sefShiftedAlpha_def {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (αs : ι → (ZMod n)ˣ) (c : ι → ZMod 2) :
    sefShiftedAlpha αs c = ∏ i, αs i ^ (c i).val :=
  sorry

/-- The source's `β := π₁^{e₁/2} ⋯ π_k^{e_k/2} δ^{-e_{k+1}/2}`: the halves `q` of the combined
exponents and the halved final exponent `bq` are explicit integer data, so the last factor `δ^{bq}`
may be a negative power of the shared shift. -/
noncomputable def sefShiftedBeta {n : ℕ} (primes : List ℕ) (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ)
    (q : Fin primes.length → ℤ) (bq : ℤ) : (ZMod n)ˣ :=
  (∏ j, π (primes.get j) ^ q j) * δ ^ bq

/-- Defining companion for `sefShiftedBeta`. -/
theorem sefShiftedBeta_apply {n : ℕ} (primes : List ℕ) (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ)
    (q : Fin primes.length → ℤ) (bq : ℤ) :
    sefShiftedBeta primes π δ q bq = (∏ j, π (primes.get j) ^ q j) * δ ^ bq :=
  sorry

/-- The source's `γ := α / β`, the quotient whose square is `1` by the SEF analysis. -/
def sefShiftedGamma {n : ℕ} (α β : (ZMod n)ˣ) : (ZMod n)ˣ :=
  α / β

/-- Defining companion for `sefShiftedGamma`. -/
theorem sefShiftedGamma_def {n : ℕ} (α β : (ZMod n)ˣ) : sefShiftedGamma α β = α / β :=
  sorry

/-- The computed candidate factor `gcd(rep(γ - 1), n)` of Algorithm SEF, where `rep(γ - 1)` is the
representative of `γ - 1` in `{0, …, n - 1}`. -/
def sefShiftedFactor {n : ℕ} (γ : (ZMod n)ˣ) : ℕ :=
  Nat.gcd ((γ : ZMod n) - 1).val n

/-- Defining companion for `sefShiftedFactor`. -/
theorem sefShiftedFactor_def {n : ℕ} (γ : (ZMod n)ˣ) :
    sefShiftedFactor γ = Nat.gcd (((γ : ZMod n) - 1).val) n :=
  sorry

/-- The gcd step on `γ`: a nontrivial factor `factor` of `n`, strictly between `1` and `n`, that
divides `n` and is congruent to `0` modulo `rep(γ - 1)`. -/
def sefShiftedSplits {n : ℕ} (γ : (ZMod n)ˣ) (factor : ℕ) : Prop :=
  factor ∣ n ∧ 1 < factor ∧ factor < n ∧ factor ∣ ((γ : ZMod n) - 1).val

/-- Defining companion for `sefShiftedSplits`. -/
theorem sefShiftedSplits_def {n : ℕ} (γ : (ZMod n)ˣ) (factor : ℕ) :
    sefShiftedSplits γ factor ↔
      factor ∣ n ∧ 1 < factor ∧ factor < n ∧ factor ∣ (((γ : ZMod n) - 1).val) :=
  sorry

/-- A Stage-1 run of Algorithm SEF: `k + 2` shifted relations against one shared shift `δ`. -/
abbrev SefShiftedRelations {n : ℕ} (primes : List ℕ) (_π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ)
    (k : ℕ) : Type :=
  Fin (k + 2) → SefShiftedWitness primes δ

/-- Stage 2 of Algorithm SEF: the non-Prop output data, namely the coefficients `c`, the final
exponent `b = e_{k+1}`, `α`, `β`, and `γ`; the candidate factor `gcd(rep(γ - 1), n)` is derived
from `γ`. The index `depends : Bool` records whether the Stage-2 coefficients satisfy the source's
dependence `hc : ∑ᵢ cᵢ v̄ᵢ = 0`, which the run requires. -/
structure SefShiftedOutcome {n : ℕ} (k : ℕ) (depends : Bool) where
  /-- The binary coefficients `cᵢ` found by Gaussian elimination over `ℤ₂`. -/
  c : Fin (k + 2) → ZMod 2
  /-- The final exponent `e_{k+1} = ∑ᵢ cᵢ`. -/
  b : ℤ
  /-- The product `α := ∏ᵢ αᵢ^{cᵢ}`. -/
  α : (ZMod n)ˣ
  /-- The square-root candidate `β := ∏ⱼ πⱼ^{eⱼ/2} δ^{-b/2}`. -/
  β : (ZMod n)ˣ
  /-- The quotient `γ := α / β`. -/
  γ : (ZMod n)ˣ

/-- The `Bool` flag recording whether the Stage-2 coefficients `c` annihilate the Stage-1
exponent images, `∑ᵢ cᵢ v̄ᵢ = 0` in `(ZMod 2)^{k+1}` for `vᵢ = (eᵢ₁, …, eᵢ_k, 1)`. -/
noncomputable def sefShiftedDepends {n : ℕ} {k : ℕ} (primes : List ℕ)
    {δ : (ZMod n)ˣ} (R : Fin (k + 2) → SefShiftedWitness primes δ) (c : Fin (k + 2) → ZMod 2) :
    Bool :=
  @decide ((fun j ↦ ∑ i, c i * (((if h : (j : ℕ) < primes.length then
    ((R i).e ⟨j, h⟩ : ℤ) else 1) : ℤ) : ZMod 2)) = 0)
    (Classical.propDecidable _)

/-- The Stage-2 linear dependence of binary coefficients `c` on the Stage-1 exponent vectors
`vᵢ = (eᵢ₁, …, eᵢ_k, 1)`, as an element of `(ZMod 2)^{k+1}`: the coordinate at `j` is
`∑ᵢ cᵢ vᵢⱼ` reduced modulo `2`. The source's condition `∑ᵢ cᵢ vᵢ ∈ 2ℤ^{k+1}` is exactly the
vanishing of this function, i.e. `sefShiftedCoefficientSum primes R c = 0`. -/
noncomputable def sefShiftedCoefficientSum {n : ℕ} (primes : List ℕ) {δ : (ZMod n)ˣ} {k : ℕ}
    (R : Fin (k + 2) → SefShiftedWitness primes δ) (c : Fin (k + 2) → ZMod 2) :
    Fin (k + 1) → ZMod 2 :=
  fun j ↦ ∑ i, c i * (((if h : (j : ℕ) < primes.length then
    ((R i).e ⟨j, h⟩ : ℤ) else 1) : ℤ) : ZMod 2)

/-- The dependence flag is `true` for coefficients satisfying the Stage-2 dependence relation. -/
theorem sefShiftedDepends_eq_true {n : ℕ} {primes : List ℕ} {k : ℕ} {δ : (ZMod n)ˣ}
    (R : Fin (k + 2) → SefShiftedWitness primes δ) (c : Fin (k + 2) → ZMod 2)
    (hc : (fun j ↦ ∑ i, c i * (((if h : (j : ℕ) < primes.length then
      ((R i).e ⟨j, h⟩ : ℤ) else 1) : ℤ) : ZMod 2)) = 0) :
    sefShiftedDepends primes R c = true :=
  sorry

/-- Stage 2 of Algorithm SEF: given the `k + 2` Stage-1 witnesses `R`, the binary coefficients `c`
of the Gaussian-elimination step, and the dependence proof `hc : ∑ᵢ cᵢ v̄ᵢ = 0` in
`(ZMod 2)^{k+1}` (i.e. `∑ᵢ cᵢ vᵢ ∈ 2ℤ^{k+1}` for `vᵢ = (eᵢ₁, …, eᵢ_k, 1)`), build the output
data `α := ∏ᵢ αᵢ^{cᵢ}`, `β := ∏ⱼ πⱼ^{eⱼ/2} δ^{-b/2}` for `eⱼ = ∑ᵢ cᵢ eᵢⱼ` and `b := ∑ᵢ cᵢ`, and
`γ := α / β`; the parity of `eⱼ` and `b` is part of the deferred correctness proof. -/
noncomputable def sefShiftedStage2 {n : ℕ} (primes : List ℕ) (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ)
    (k : ℕ) (hk : k = primes.length) (R : Fin (k + 2) → SefShiftedWitness primes δ)
    (c : Fin (k + 2) → ZMod 2) :
    SefShiftedOutcome (n := n) k (sefShiftedDepends primes R c) :=
  { c := c
    b := ∑ i, ((c i).val : ℤ)
    α := sefShiftedAlpha (fun i ↦ (R i).α) c
    β := sefShiftedBeta primes π δ
      (fun j ↦ (∑ i, ((c i).val : ℤ) * ((R i).e j : ℤ)) / 2) (-(∑ i, ((c i).val : ℤ)) / 2)
    γ := sefShiftedGamma (sefShiftedAlpha (fun i ↦ (R i).α) c)
      (sefShiftedBeta primes π δ
        (fun j ↦ (∑ i, ((c i).val : ℤ) * ((R i).e j : ℤ)) / 2) (-(∑ i, ((c i).val : ℤ)) / 2)) }

/-- The Stage-2 assembly computes `γ = α / β`, with `b = ∑ᵢ cᵢ` and the combined exponents
`eⱼ = ∑ᵢ cᵢ eᵢⱼ`. -/
theorem sefShiftedStage2_gamma {n : ℕ} (primes : List ℕ) (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ)
    (k : ℕ) (hk : k = primes.length) (R : Fin (k + 2) → SefShiftedWitness primes δ)
    (c : Fin (k + 2) → ZMod 2) :
    (sefShiftedStage2 primes π δ k hk R c).γ =
      sefShiftedAlpha (fun i ↦ (R i).α) c / (sefShiftedStage2 primes π δ k hk R c).β ∧
      (sefShiftedStage2 primes π δ k hk R c).b = ∑ i, ((c i).val : ℤ) :=
  sorry

/-- A Stage-2 output `O` on the Stage-1 witnesses `R` and coefficients `c`: it has coefficients `c`,
final exponent `b = e_{k+1} = ∑ᵢ cᵢ`, and ratio `γ = α / β`. This is the stage-independent
interface between the Stage-2 assembly and the source's `"failure"` / `gcd` branches. -/
def SefShiftedOutcome.IsStage2Of {n : ℕ} {primes : List ℕ} {δ : (ZMod n)ˣ} {k : ℕ}
    (O : SefShiftedOutcome (n := n) k true)
    (R : Fin (k + 2) → SefShiftedWitness primes δ) (c : Fin (k + 2) → ZMod 2) : Prop :=
  O.c = c ∧ O.b = ∑ i, ((c i).val : ℤ) ∧ O.γ = sefShiftedGamma O.α O.β

/-- Stage 2 of Algorithm SEF from the dependence `hc : sefShiftedCoefficientSum primes R c = 0`:
the output reports the coefficients and exponents of `hc`, with `γ = α / β`. The `depends`
coordinate is the assembly's actual dependence flag. -/
noncomputable def SefShiftedRun {n : ℕ} (primes : List ℕ) (π : ℕ → (ZMod n)ˣ) (δ : (ZMod n)ˣ)
    (k : ℕ) (hk : k = primes.length) (R : Fin (k + 2) → SefShiftedWitness primes δ)
    (c : Fin (k + 2) → ZMod 2) (hc : sefShiftedCoefficientSum primes R c = 0) :
    SefShiftedOutcome (n := n) k (sefShiftedDepends primes R c) :=
  sefShiftedStage2 primes π δ k hk R c

/-- The `"failure"` test `γ = ±1` of Algorithm SEF on a Stage-2 output, for any dependence flag. -/
def SefShiftedOutcome.IsFailure {n : ℕ} {k : ℕ} (depends : Bool)
    (O : SefShiftedOutcome (n := n) k depends) : Prop :=
  O.γ = 1 ∨ O.γ = -1

end Ch15

end

-- Canonical and item-local owners reused by this foundation (checked, not redefined):
#check @Ch15.shiftedSearchValue
#check @Ch15.ShiftedRelation
#check @Ch15.relation_shifted_eq_of_smooth
#check @Ch15.prod_exponents_eq
