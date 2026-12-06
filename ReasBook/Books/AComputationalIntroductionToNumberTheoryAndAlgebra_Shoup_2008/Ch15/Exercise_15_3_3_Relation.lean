/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Assumption_15_2_1_PrimeUnits
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Exercise 15.3.3 (foundation): smooth integers, relation exponents, and the search residue

Reusable primitive API extracted from the description of the simplified first stage of
Algorithm SEF (Shoup, §15.3, Exercise 15.3.3).

The source fixes the primes `p₁, …, p_k` up to the smoothness parameter `y`, writes
`πᵢ := [pᵢ]ₙ ∈ Zₙ*`, and looks for relations

> `αᵢ² = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`   (15.6)

for `i = 1, …, k + 1`, with `αᵢ ∈ Zₙ*` and `eᵢⱼ ∈ ℤ`. Each such relation is obtained by sampling
`αᵢ ∈ Zₙ*` at random, squaring it, and trial-dividing `mᵢ := rep(αᵢ²)` by the primes `p₁, …, p_k`;
if `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}` one reads off the exponents `eᵢⱼ`, and the exponent vector
`vᵢ := (eᵢ₁, …, eᵢ_k)` is the multiplicative relation carried by `αᵢ`.

Translation. The canonical owner of "factor `m` over the prime family `primes`" is mathlib's
multiplicity `Nat.factorization m : ℕ →₀ ℕ`, so "`p₁^{e₁} ⋯ p_k^{e_k} = m`" is stated as the
exponents `eⱼ = m.factorization (primes j)` together with the reconstruction
`∏ⱼ (primes j) ^ (m.factorization (primes j)) = m`. Smoothness "with respect to `primes`" is the
narrow condition `SmoothOver primes m` that every prime dividing `m` is one of the `primes j`. The
residues `α ∈ Zₙ*` are navigated as units of `ZMod n`, and `rep` is the canonical section
`ZMod.val` (the unique representative in `{0, …, n - 1}`).
-/

public section

namespace Ch15

/-- A positive integer `m` is *smooth over* the finite list of integers `primes` when every prime
appearing in the factorization of `m` is one of the `primes j`. This is the precise reading of
Shoup's "`m` factors as `p₁^{e₁} ⋯ p_k^{e_k}`": it is the condition under which `m.factorization`
is supported on the `primes j`. -/
def SmoothOver (primes : List ℕ) (m : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ m → p ∈ primes

/-- Defining companion for `SmoothOver`: `m` is smooth over `primes` exactly when every prime
dividing `m` belongs to `primes`. -/
theorem smoothOver_iff (primes : List ℕ) (m : ℕ) :
    SmoothOver primes m ↔ ∀ p, p.Prime → p ∣ m → p ∈ primes :=
  Iff.rfl

/-- The exponent vector `v := (e₁, …, eₖ)` of a relation, read from the factorization of `m` over
the prime list `primes`: the `j`-th coordinate is `m.factorization (primes j)`. -/
def exponents (primes : List ℕ) (m : ℕ) : List ℕ := primes.map (fun p ↦ m.factorization p)

/-- Defining companion for `exponents`: coordinatewise the exponent vector of `m` over `primes` is
`m.factorization`, applied to each prime of the list. -/
theorem exponents_eq_map (primes : List ℕ) (m : ℕ) :
    exponents primes m = primes.map (fun p ↦ m.factorization p) := sorry

/-- The exponents reconstruct the integer `m`: for a `primes`-smooth `m` the multiplicity data along
`primes` multiplies back to `m`, matching `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}`. The positivity hypothesis
`0 < m` is needed because `SmoothOver primes 0` holds vacuously while the empty product is `1`. -/
theorem prod_exponents_eq (primes : List ℕ) {m : ℕ} (hpos : 0 < m) (hm : SmoothOver primes m) :
    (primes.map (fun p ↦ p ^ m.factorization p)).prod = m :=
  sorry

/- The source residue `πᵢ := [pᵢ]ₙ ∈ Zₙ*`: a prime `p` coprime to `n` is sent to the unit
`ZMod.unitOfCoprime p h`. This is the multiplicative generator of a Stage-1 relation (15.6). -/
#check @Ch15.primeUnit

/-- The search value `mᵢ := rep(αᵢ²)`: the representative in `{0, …, n - 1}` of the square of the
sampled unit `αᵢ ∈ Zₙ*`, i.e. `((αᵢ : ZMod n) ^ 2).val`. Trial division boils down to factoring
this natural number. -/
def searchValue {n : ℕ} (α : (ZMod n)ˣ) : ℕ := ((α : ZMod n) ^ 2).val

/-- Defining companion for `searchValue`: the search value of `α` is the representative of `α ^ 2`,
`((α : ZMod n) ^ 2).val`. -/
theorem searchValue_def {n : ℕ} (α : (ZMod n)ˣ) : searchValue α = ((α : ZMod n) ^ 2).val := sorry

/-- The search value of a unit is nonzero whenever the modulus exceeds `1`, so the vacuous
smoothness of `0` is excluded when reading off exponents. -/
theorem searchValue_ne_zero {n : ℕ} (hn : 1 < n) (α : (ZMod n)ˣ) : searchValue α ≠ 0 := sorry

/-- The source prime family `p₁, …, p_k` up to the smoothness parameter `y`: each `primes j` is
prime, lies below `y`, and is coprime to the modulus `n`, so that `πⱼ := [pⱼ]ₙ ∈ Zₙ*` is a unit.
The enumeration is pairwise distinct, which makes the multiplicity vector of any `m` over the family
the unique exponent vector `e` with `∏ⱼ pⱼ ^ eⱼ = m`, and `complete` records that the family is
exactly the primes at most `y`. -/
structure SmoothPrimeFamily (n y : ℕ) where
  /-- The number `k` of primes in the family. -/
  k : ℕ
  /-- The primes `p₁, …, p_k` of the source. -/
  primes : Fin k → ℕ
  /-- Each `primes j` is prime. -/
  prime : ∀ j, (primes j).Prime
  /-- Each `primes j` is bounded by the smoothness parameter `y`. -/
  le_y : ∀ j, primes j ≤ y
  /-- Each `primes j` is coprime to `n`, so that `[primes j]ₙ` is a unit. -/
  coprime : ∀ j, Nat.Coprime (primes j) n
  /-- The family is pairwise distinct. -/
  distinct : Function.Injective primes
  /-- Every prime at most `y` occurs in the family. -/
  complete : ∀ p, p.Prime → p ≤ y → ∃ j, primes j = p

namespace SmoothPrimeFamily

variable {n y : ℕ} (P : SmoothPrimeFamily n y)

/-- The source residue `πⱼ := [pⱼ]ₙ ∈ Zₙ*` attached to the `j`-th prime of the family. -/
noncomputable def primeUnit (j : Fin P.k) : (ZMod n)ˣ :=
  Ch15.primeUnit n (P.primes j) (P.coprime j)

/-- Coercion bridge: inside `ZMod n` the unit `πⱼ` reduces to the residue of `pⱼ`. -/
theorem primeUnit_coe (j : Fin P.k) : (P.primeUnit j : ZMod n) = (P.primes j : ZMod n) :=
  sorry

/-- The family consists of the primes at most `y`: any prime bound by `y` is one of the `pⱼ`. -/
theorem mem_primes {p : ℕ} (hp : p.Prime) (hy : p ≤ y) : ∃ j, P.primes j = p :=
  P.complete p hp hy

end SmoothPrimeFamily

/-- The source prime of the family, viewed as a unit, divides the search value when its exponent in
the search value is positive: `pⱼ ∣ rep(α²)` as soon as `0 < (rep(α²)).factorization pⱼ`. -/
theorem prime_dvd_searchValue_of_factorization_pos {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (j : Fin P.k) (hj : 0 < (searchValue α).factorization (P.primes j)) :
    P.primes j ∣ searchValue α := sorry

/-- The right-hand factor of relation (15.6), `π₁^{e₁} ⋯ π_k^{e_k} ∈ Zₙ*`, as the product of the
prime units of the family raised to the integer exponents `e`. -/
noncomputable def relationProduct {n y : ℕ} (P : SmoothPrimeFamily n y) (e : Fin P.k → ℤ) :
    (ZMod n)ˣ :=
  ∏ j, P.primeUnit j ^ e j

/-- Defining companion for `relationProduct`: it is the finite product `∏ⱼ πⱼ ^ (e j)`. -/
theorem relationProduct_def {n y : ℕ} (P : SmoothPrimeFamily n y) (e : Fin P.k → ℤ) :
    relationProduct P e = ∏ j, P.primeUnit j ^ e j :=
  sorry

/-- Relation (15.6) for a sampled unit: `α² = π₁^{e₁} ⋯ π_k^{e_k}` in `Zₙ*`, with the exponents
read off as factorization multiplicities `e j = rep(α²).factorization pⱼ`. -/
structure SefRelation {n y : ℕ} (P : SmoothPrimeFamily n y) where
  /-- The sampled unit `αᵢ ∈ Zₙ*`. -/
  α : (ZMod n)ˣ
  /-- The exponents `eᵢⱼ = rep(αᵢ²).factorization pⱼ`. -/
  e : Fin P.k → ℕ
  /-- The relation (15.6), `∏ⱼ πⱼ ^ (e j) = α ^ 2`. -/
  relation : relationProduct P (fun j ↦ (e j : ℤ)) = α ^ 2

/-- A successful trial division of `mᵢ = rep(αᵢ²)` by the primes of the family: the exponents
`e j` and the source display `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}`. -/
structure TrialDivision {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ) where
  /-- The exponents `eᵢⱼ = mᵢ.factorization pⱼ` of the trial division. -/
  e : Fin P.k → ℕ
  /-- The trial-division display `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}`. -/
  reconstruction : (∏ j, (P.primes j) ^ (e j)) = searchValue α

/-- By trial division, a successful trial division of `mᵢ = rep(αᵢ²)` over the family gives
relation (15.6) for the source's factorization exponents `eⱼ = rep(α²).factorization pⱼ`:
`π₁^{e₁} ⋯ π_k^{e_k} = α ^ 2` in `Zₙ*`. -/
theorem TrialDivision.reconstruction_relation {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (T : TrialDivision P α) :
    relationProduct P (fun j ↦ ((searchValue α).factorization (P.primes j) : ℤ)) = α ^ 2 :=
  sorry

/-- The factorization exponents `eⱼ = rep(α²).factorization pⱼ` of a successful trial division give
relation (15.6): `π₁^{e₁} ⋯ π_k^{e_k} = α ^ 2` in `Zₙ*`. -/
theorem TrialDivision.factorization_relation {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (T : TrialDivision P α) :
    relationProduct P (fun j ↦ ((searchValue α).factorization (P.primes j) : ℤ)) = α ^ 2 :=
  sorry

/-- An unsuccessful trial division of `mᵢ = rep(αᵢ²)`: no exponent vector factors the search value
`mᵢ` by the primes of the family. This is the source's "if not, we just keep trying" branch; the
search value itself is fixed by `α`, so failure is a predicate on the sample `α` alone. -/
def TrialFailure {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ) : Prop :=
  ¬ ∃ e : Fin P.k → ℕ, (∏ j, (P.primes j) ^ (e j)) = searchValue α

/-- Defining companion for `TrialFailure`: trial division of `mᵢ = rep(αᵢ²)` fails exactly when no
exponent vector reconstructs the search value over the prime family. -/
theorem trialFailure_iff {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ) :
    TrialFailure P α ↔ ¬ ∃ e : Fin P.k → ℕ, (∏ j, (P.primes j) ^ (e j)) = searchValue α :=
  Iff.rfl

/-- One Stage-1 trial on the sampled unit `αᵢ`: either trial division of `mᵢ = rep(αᵢ²)` succeeds,
yielding the exponents `eᵢⱼ`, or it fails and the sample `αᵢ` is retried. The decision on failure is
supplied explicitly, keeping the branch data concrete. -/
noncomputable def trialOutcome {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (h : Decidable (TrialFailure P α)) : TrialDivision P α ⊕ PUnit :=
  match h with
  | isTrue _ => Sum.inr PUnit.unit
  | isFalse hs =>
    Sum.inl
      { e := Classical.choose (not_not.mp ((trialFailure_iff P α).not.mp hs))
        reconstruction := Classical.choose_spec
          (not_not.mp ((trialFailure_iff P α).not.mp hs)) }

/-- Canonical decidability of the retry predicate `TrialFailure P α`: trial division of
`mᵢ = rep(αᵢ²)` either has exponents reconstructing the search value or it does not, and this is the
classical instance `trialOutcome` runs on. -/
noncomputable instance trialFailureDecidable {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) : Decidable (TrialFailure P α) :=
  Classical.dec (TrialFailure P α)

/-- Companion for `trialOutcome`: the successful branch holds exactly when trial division fails is
false, i.e. when some exponent vector reconstructs `mᵢ = rep(αᵢ²)`. -/
theorem trialOutcome_success_iff {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (h : Decidable (TrialFailure P α)) :
    (∃ T : TrialDivision P α, (∏ j, (P.primes j) ^ (T.e j)) = searchValue α) ↔
      (trialOutcome P α h).isLeft :=
  sorry

/-- Companion for `trialOutcome`: retrying is required exactly in the failure branch, i.e. when
`trialOutcome` returns the `Sum.inr` retry marker. -/
theorem trialOutcome_retry_iff {n y : ℕ} (P : SmoothPrimeFamily n y) (α : (ZMod n)ˣ)
    (h : Decidable (TrialFailure P α)) :
    TrialFailure P α ↔ (trialOutcome P α h).isRight :=
  sorry

/-- The positive search value `rep(α²)` of a unit is nonzero, so the vacuous smoothness of `0` is
excluded when reading off exponents. -/
theorem searchValue_pos {n : ℕ} (hn : 1 < n) (α : (ZMod n)ˣ) : 0 < searchValue α :=
  sorry

/-- A successful trial division produces the relation (15.6), with the sampled unit `α`, the
factorization exponents `rep(α²).factorization pⱼ` (which coincide with the trial-division
exponents `T.e` by uniqueness of reconstruction), and the relation proved from the reconstruction of
`rep(α²)` over the family. -/
noncomputable def TrialDivision.toRelation {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (T : TrialDivision P α) :
    SefRelation P :=
  { α := α
    e := fun j ↦ (searchValue α).factorization (P.primes j)
    relation := T.reconstruction_relation P α }

/-- Companion for `TrialDivision.toRelation`: it preserves the sampled unit. -/
theorem TrialDivision.toRelation_alpha {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (T : TrialDivision P α) :
    (TrialDivision.toRelation P α T).α = α :=
  sorry

/-- Companion for `TrialDivision.toRelation`: the exponents of the produced relation are the
trial-division exponents of the search value. -/
theorem TrialDivision.toRelation_e {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (T : TrialDivision P α) :
    (TrialDivision.toRelation P α T).e = T.e :=
  sorry

/-- Companion for `TrialDivision.toRelation`: the exponents of the produced relation are the
factorization multiplicities `rep(α²).factorization pⱼ`. -/
theorem TrialDivision.toRelation_e_eq {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (T : TrialDivision P α) :
    (TrialDivision.toRelation P α T).e = fun j ↦ (searchValue α).factorization (P.primes j) :=
  sorry

/-- Companion for `TrialDivision.toRelation`: the produced relation satisfies relation (15.6),
`π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k} = αᵢ ^ 2` in `Zₙ*`. -/
theorem TrialDivision.toRelation_relation {n y : ℕ} (P : SmoothPrimeFamily n y)
    (α : (ZMod n)ˣ) (T : TrialDivision P α) :
    relationProduct P (fun j ↦ ((TrialDivision.toRelation P α T).e j : ℤ)) =
      (TrialDivision.toRelation P α T).α ^ 2 :=
  (TrialDivision.toRelation P α T).relation

/-- The search value `rep(α²)` of a unit is positive when the modulus exceeds `1`: the positive
input needed before reading off factorization exponents. -/
theorem searchValue_pos_of_one_lt {n : ℕ} (hn : 1 < n) (α : (ZMod n)ˣ) : 0 < searchValue α :=
  searchValue_pos hn α

/-- The `(k + 1)`-indexed collection of relations (15.6) gathered in Stage 1. -/
structure SefRelations {n y : ℕ} (P : SmoothPrimeFamily n y) where
  /-- The `k + 1` sampled relations `αᵢ² = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`, `i = 1, …, k + 1`. -/
  rel : Fin (P.k + 1) → SefRelation P

/-- Projection companion: for `i : Fin (k + 1)`, relation (15.6) reads
`π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k} = αᵢ ^ 2` in `Zₙ*`. -/
theorem SefRelations.relation {n y : ℕ} (P : SmoothPrimeFamily n y) (R : SefRelations P)
    (i : Fin (P.k + 1)) : relationProduct P (fun j ↦ ((R.rel i).e j : ℤ)) = (R.rel i).α ^ 2 :=
  sorry

/-- The exponents supported on prime divisors of `m` reconstruct a divisor of `m`:
`∏ⱼ pⱼ ^ eⱼ ∣ m` as soon as `pⱼ ∣ m` for every `j` with nonzero exponent. This is the
positivity-free form of the source display `mᵢ = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}`, which is what turns a
successful Stage-1 trial division into relation (15.6) without any hypothesis on the modulus. -/
theorem prod_of_exponent_support {n y : ℕ} (P : SmoothPrimeFamily n y) {m : ℕ}
    {e : Fin P.k → ℕ} (h : ∀ j, 0 < e j → P.primes j ∣ m) :
    (∏ j, (P.primes j) ^ (e j)) ∣ m :=
  sorry

/-- The exponent reconstruction that makes clause (2) true: for a positive `P.primes`-smooth value
`m` whose multiplicities over the pairwise distinct family `P.primes` reconstruct `m`, the trial
division exponent vector is `e`. Smoothness is needed: a family prime with exponent `0` may still
divide `m` (e.g. `m = 4` over `2, 3` with exponents `(2, 0)`). -/
theorem exponents_eq_of_reconstruction {n y : ℕ} (P : SmoothPrimeFamily n y) {m : ℕ}
    (hpos : 0 < m) (hm : SmoothOver (List.ofFn P.primes) m) {e : Fin P.k → ℕ}
    (h : (∏ j, (P.primes j) ^ (e j)) = m) :
    e = fun j ↦ m.factorization (P.primes j) :=
  sorry

end Ch15

end
