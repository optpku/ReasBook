/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_3_2_Modification
public import Mathlib.Data.ZMod.Units

/-!
# Remark 15.3.2: modification of Stage 1 — the shifted relation family (15.7)

Shoup, §15.3 *An algorithm for factoring integers*, Remark 15.3.2. To make Theorem 15.1 apply to
squares modulo `n`, Stage 1 generates, instead of the relations (15.6), the shifted relations

> `αᵢ² δ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`   (15.7)

for `i = 1, …, k + 2`, where `eᵢ₁, …, eᵢ_k ∈ ℤ`, `αᵢ ∈ Zₙ*` for each `i`, and `δ ∈ Zₙ*`, with the
value `δ` the *same* in all relations.

Translation. The relation shape is owned by the item-local foundation as the predicate
`Ch15.ShiftedRelation primes α δ` (factorability of the shifted representative `rep(α² δ)`) together
with the data owner `Ch15.shiftedSearchValue α δ`, and the multiplicative display (15.7) is
recovered by `Ch15.relation_shifted_eq_of_smooth`. This target keeps the labeled source-facing
statement: the *uniformity* of the shift `δ` across the whole relation family, expressed with an
explicit finite index type and a single shared unit `δ`.
-/

public section

namespace Ch15

/-- Remark 15.3.2: for the fixed prime family `primes`, one shared shift `δ ∈ Zₙ*`, and a finite
family of residues `αᵢ ∈ Zₙ*` indexed by `ι` (the source index set is `i = 1, …, k + 2`), if every
`αᵢ` carries a shifted relation (15.7) against that same `δ`, then every one of them satisfies the
display `αᵢ² δ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`. The source display becomes the equality
`∏ⱼ (π p) ^ (eᵢⱼ) = αᵢ ^ 2 * δ` in `ZMod n`, with the exponents `eᵢⱼ ∈ ℤ` read off the shifted
representative `rep(αᵢ² δ) = shiftedSearchValue αᵢ δ`. -/
theorem shiftedRelations_eq_of_smooth (n : ℕ) (primes : List ℕ) (π : ℕ → (ZMod n)ˣ)
    (hprimes : primes.Nodup)
    (hπ : ∀ p ∈ primes, (π p : ZMod n) = (p : ZMod n)) {ι : Type} (α : ι → (ZMod n)ˣ)
    (δ : (ZMod n)ˣ) (h : ∀ i, ShiftedRelation primes (α i) δ) :
    ∀ i, (primes.map (fun p ↦ π p ^ (shiftedSearchValue (α i) δ).factorization p)).prod
      = α i ^ 2 * δ :=
  sorry

end Ch15

end

-- Canonical and item-local owners reused by this item (checked, not redefined):
--   the unit group `(ZMod n)ˣ`, its `ZMod.val` representative and coprime constructor, the
--   multiplicity owner `Nat.factorization`, the smoothness criterion `Ch15.SmoothOver`, the
--   unshifted Stage-1 value `Ch15.searchValue`, and the shifted-relation foundation.
#check @ZMod.val
#check @ZMod.unitOfCoprime
#check @Nat.factorization
#check @Ch15.SmoothOver
#check @Ch15.searchValue
#check @Ch15.primeUnit
#check @Ch15.shiftedSearchValue
#check @Ch15.ShiftedRelation
#check @Ch15.shiftedRelation_iff
#check @Ch15.relation_shifted_eq_of_smooth
#check @Ch15.shiftedRelations_eq_of_smooth
