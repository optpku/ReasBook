/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_3_Relation
public import Mathlib.Data.ZMod.Units

/-!
# Remark 15.3.2 (foundation): the shifted Stage-1 relation shape (15.7)

Reusable primitive API for the modification of Algorithm SEF described in Shoup, §15.3, *An
algorithm for factoring integers*, Remark 15.3.2. To make Theorem 15.1 apply, Stage 1 stops looking
for relations `αᵢ² = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}` (15.6) and instead searches for the shifted relations

> `αᵢ² δ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`   (15.7)

for `i = 1, …, k + 2`, where `eᵢⱼ ∈ ℤ`, `αᵢ ∈ Zₙ*` for each `i`, and the shift `δ ∈ Zₙ*` is the
*same* value in all relations.

Translation. The left-hand side of (15.7) is again read through the canonical section `ZMod.val`
(the representative in `{0, …, n - 1}`), exactly as `Ch15.searchValue` reads `rep(αᵢ²)`; here the
search value is that of the shifted residue `αᵢ² δ`. Its factorability over the fixed prime family
is `Ch15.SmoothOver` of that representative, the same criterion as for (15.6). The multiplicative
content of (15.7) is recovered by `relation_shifted_eq_of_smooth`, an equality in `ZMod n` mirroring
`Ch15.relation_eq_sq_of_smooth`. The units `δ` and `αᵢ` live in `(ZMod n)ˣ`, so `δ ∈ Zₙ*` and the
invertibility needed by the Stage-2 coset argument are carried by the type rather than assumed.
-/

public section

namespace Ch15

/-- The shifted search value `mᵢ := rep(αᵢ² δ)`, the representative in `{0, …, n - 1}` of the
residue `αᵢ ^ 2 * δ` of the unit `αᵢ ∈ Zₙ*` shifted by `δ ∈ Zₙ*`. This is the left-hand side of
(15.7), fed to trial division exactly as `rep(αᵢ²)` is for (15.6). -/
def shiftedSearchValue {n : ℕ} (α δ : (ZMod n)ˣ) : ℕ := ((α : ZMod n) ^ 2 * (δ : ZMod n)).val

/-- Defining companion for `shiftedSearchValue`: the shifted search value is the representative of
`α ^ 2 * δ`, i.e. `((α : ZMod n) ^ 2 * (δ : ZMod n)).val`. -/
theorem shiftedSearchValue_def {n : ℕ} (α δ : (ZMod n)ˣ) :
    shiftedSearchValue α δ = ((α : ZMod n) ^ 2 * (δ : ZMod n)).val :=
  sorry

/-- The shifted relation shape (15.7): for a unit `αᵢ ∈ Zₙ*`, a shift `δ ∈ Zₙ*`, and the fixed prime
family `primes`, the shifted representative `rep(αᵢ² δ) = shiftedSearchValue αᵢ δ` factors over
`primes`. This is precisely the condition under which the source's display
`αᵢ² δ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}` has exponents `eᵢⱼ` read off the factorization of `rep(αᵢ² δ)`. -/
def ShiftedRelation {n : ℕ} (primes : List ℕ) (α δ : (ZMod n)ˣ) : Prop :=
  SmoothOver primes (shiftedSearchValue α δ)

/-- Defining companion and membership criterion for `ShiftedRelation`: the shifted relation holds
exactly when every prime dividing `rep(α² δ)` belongs to `primes`, i.e.
`∀ p, p.Prime → p ∣ shiftedSearchValue α δ → p ∈ primes`. -/
theorem shiftedRelation_iff {n : ℕ} (primes : List ℕ) (α δ : (ZMod n)ˣ) :
    ShiftedRelation primes α δ ↔
      ∀ p, p.Prime → p ∣ shiftedSearchValue α δ → p ∈ primes :=
  sorry

/-- Factorability form of `ShiftedRelation`: `rep(α² δ)` has a full factorization over the prime
family `primes`, `rep(α² δ) = ∏ⱼ pⱼ ^ (rep(α² δ)).factorization pⱼ`, which is the source's
`rep(αᵢ² δ) = p₁^{eᵢ₁} ⋯ p_k^{eᵢ_k}`. -/
theorem shiftedSearchValue_factorization {n : ℕ} (hn : 1 < n) (primes : List ℕ) (hprimes : primes.Nodup)
    (α δ : (ZMod n)ˣ) (h : ShiftedRelation primes α δ) :
    (primes.map (fun p ↦ p ^ (shiftedSearchValue α δ).factorization p)).prod =
      shiftedSearchValue α δ :=
  sorry

/-- The source display (15.7) recovered as an equality in `ZMod n`: for a unit family `π` attached
to the prime family `primes` (with `(π p : ZMod n) = (p : ZMod n)`) and a shifted relation
`αᵢ² δ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}` (15.7), the exponents
`eᵢⱼ = (shiftedSearchValue αᵢ δ).factorization pⱼ`
turn the display into `∏ⱼ (πⱼ) ^ (eᵢⱼ) = αᵢ ^ 2 * δ`, mirroring `relation_eq_sq_of_smooth` for
(15.6) and the exponent reconstruction of Stage 2. -/
theorem relation_shifted_eq_of_smooth (n : ℕ) (primes : List ℕ) (π : ℕ → (ZMod n)ˣ)
    (hprimes : primes.Nodup)
    (hπ : ∀ p ∈ primes, (π p : ZMod n) = (p : ZMod n))
    (α δ : (ZMod n)ˣ) (h : ShiftedRelation primes α δ) :
    (primes.map (fun p ↦ π p ^ (shiftedSearchValue α δ).factorization p)).prod = α ^ 2 * δ :=
  sorry

end Ch15

end

-- Canonical and item-local owners reused by this foundation (checked, not redefined):
--   `@ZMod.val`, `@ZMod.unitOfCoprime`, `@Nat.factorization`, `@Ch15.SmoothOver`,
--   `@Ch15.prod_exponents_eq`, `@Ch15.searchValue`, `@Ch15.primeUnit`,
--   `@Ch15.relation_eq_sq_of_smooth`.
#check @ZMod.val
#check @Ch15.SmoothOver
#check @Ch15.prod_exponents_eq
#check @Ch15.searchValue
#check @Ch15.shiftedSearchValue
#check @Ch15.shiftedSearchValue_def
#check @Ch15.ShiftedRelation
#check @Ch15.shiftedRelation_iff
#check @Ch15.shiftedSearchValue_factorization
#check @Ch15.relation_shifted_eq_of_smooth
