/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_5_1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Definition 2.5.2: integer scalar multiples and powers of residue classes

This item continues the iterated-sum convention of Definition 2.5.1 for residue classes in the
ring `Z_n`: the integer scalar multiple `k · α` (`kα` for short) of a single residue class `α` is
the iterated sum `k · α := ∑_{i = 1}^{k} α`, with the conventions `0 · α = [0]`, `1 · α = α`,
`2 · α = α + α`, `3 · α = α + α + α`, and so on; the additive inverse of `k · α` is written
`k · (-α)` or `(-k) · α`, so that `k · α` is defined for every integer `k`. The item records the
dictionary `k[a] = [ka] = [k][a]` and the scalar identities

`k(ℓα) = (kℓ)α = ℓ(kα)`, `(k + ℓ)α = kα + ℓα`, `k(α + β) = kα + kβ`,
`(kα)β = k(αβ) = α(kβ)`.

Dually, the product `∏_{i = 1}^{k} αᵢ` of residue classes is `[1]` when `k = 0`; the product of
units `α₁, …, α_k ∈ Z_n^*` is again a unit, with `(∏_{i = 1}^{k} αᵢ)⁻¹ = ∏_{i = 1}^{k} αᵢ⁻¹`; and
for a single residue class `α` the `k`-th power is `α ^ k := ∏_{i = 1}^{k} α`, with the conventions
`α ^ 0 = [1]`, `α ^ 1 = α`, `α ^ 2 = αα`, `α ^ 3 = ααα`, and so on. When `α` lies in the unit
group `Z_n^*`, the multiplicative inverse of `α ^ k` is `(α⁻¹) ^ k`, also written `α ^ (-k)`, so
that `α ^ k` is defined for every integer `k`.

Translations used below: the residue ring `Z_n` is `ZMod n`, its unit group `Z_n^*` is
`(ZMod n)ˣ`, the source's `k · α` (and `kα`) is the canonical `ℤ`-scalar action `k • α` of the
ring structure of `ZMod n`, the source's `[a]` is the integer class `(a : ZMod n)`, and the
source's `α ^ k` is the canonical power `α ^ k` (`npow` for `ℕ` exponents, `zpow` for `ℤ`
exponents on the unit group). The source's own `k · α` and `kα` notation is deliberately not
introduced: the canonical `•` and `^` operators already own it.

The scalar/dictionary/identity clauses of this item are the very same mathematics that
Definition 2.5.1 already owns as the reusable `ZMod.zsmul_*` family, so they are recorded here as a
labeled `#check` reuse block (decision-ladder step 1) rather than re-declared, avoiding duplicate
public API. The genuinely new content of this item is the multiplicative/power side, formalized as
the atomic companion theorems below. The ambient "`n` is a positive integer" of Section 2.5 is a
precondition of the residue-class construction rather than a hypothesis of these identities, so no
positivity side condition is carried here.
-/

public section

namespace ZMod

-- Reused Definition 2.5.1 owners: the source's integer scalar multiple `k · α := ∑_{i = 1}^{k} α`, the
-- additive-inverse clause `k · (-α) = (-k) · α`, the class dictionary `k[a] = [ka] = [k][a]`, and
-- the scalar identities `k(ℓα) = (kℓ)α = ℓ(kα)`, `(k + ℓ)α = kα + ℓα`, `k(α + β) = kα + kβ`,
-- `(kα)β = k(αβ) = α(kβ)` are the reusable owners of Definition 2.5.1.
#check @ZMod.zsmul_eq_range_sum
#check @ZMod.zero_zsmul_eq_zero
#check @ZMod.zsmul_neg_eq_neg_zsmul
#check @ZMod.neg_one_zsmul_eq_neg
#check @ZMod.zsmul_intCast_eq_cast_mul
#check @ZMod.zsmul_intCast_eq_intCast_mul
#check @ZMod.zsmul_zsmul_eq_mul
#check @ZMod.zsmul_zsmul_eq_comm
#check @ZMod.add_zsmul_eq_sum
#check @ZMod.zsmul_add_eq_sum
#check @ZMod.zsmul_mul_eq_self
#check @ZMod.zsmul_mul_eq_mul_zsmul

/-- Definition 2.5.2 (1): the source's `k`-th power `α ^ k := ∏_{i = 1}^{k} α` of a single
residue class `α ∈ Z_n` is the `k`-fold product of copies of `α`, read as the `List.replicate`
indexed iterated product, `α ^ k = (List.replicate k α).prod`. -/
theorem pow_eq_prod_replicate {n : ℕ} (k : ℕ) (α : ZMod n) :
    α ^ k = (List.replicate k α).prod :=
  sorry

/-- Definition 2.5.2 (1): the source's convention `α ^ 0 = [1]` for the empty product,
`α ^ 0 = 1` in the residue ring `ZMod n`. -/
theorem pow_zero_residue {n : ℕ} (α : ZMod n) : α ^ (0 : ℕ) = 1 :=
  sorry

/-- Definition 2.5.2 (1): the source's `k`-fold product `∏_{i = 1}^{k} α` of a single residue class
`α ∈ Z_n` is the `k`-fold product of copies of `α`, read as the `Finset.range`-indexed product,
`∏ i ∈ Finset.range k, α = α ^ k`. This mirrors the `Finset.range`-sum presentation of the scalar
multiple in Definition 2.5.1. -/
theorem prod_range_eq_pow {n : ℕ} (k : ℕ) (α : ZMod n) :
    (∏ _i ∈ Finset.range k, α) = α ^ k :=
  sorry

/-- Definition 2.5.2 (2): the source's product `∏_{i = 1}^{k} αᵢ` of residue classes `αᵢ ∈ Z_n`
is `[1]` when `k = 0`, the empty product in the residue ring `ZMod n`, `(∏ i ∈ ∅, α i) = 1`. -/
theorem prod_empty_eq_one {n : ℕ} (α : ℕ → ZMod n) : (∏ i ∈ (∅ : Finset ℕ), α i) = 1 :=
  sorry

/-- Definition 2.5.2 (3): if all the `αᵢ` belong to the unit group `Z_n^*`, then so does their
product `∏_{i = 1}^{k} αᵢ`; over a finite index set `s`, `∏ i ∈ s, α i` is a unit of `ZMod n`. -/
theorem prod_isUnit {n : ℕ} {ι : Type u} (s : Finset ι) (α : ι → ZMod n)
    (hα : ∀ i ∈ s, IsUnit (α i)) : IsUnit (∏ i ∈ s, α i) :=
  sorry

/-- Definition 2.5.2 (3): for units `α₁, …, α_k ∈ Z_n^*` the multiplicative inverse of the
product is the product of the multiplicative inverses, `(∏_{i = 1}^{k} αᵢ)⁻¹ = ∏_{i = 1}^{k} αᵢ⁻¹`,
stated in the unit group `Z_n^*` over a finite index set `s`. -/
theorem prod_inv_units {n : ℕ} {ι : Type u} (s : Finset ι) (α : ι → (ZMod n)ˣ) :
    (∏ i ∈ s, α i)⁻¹ = ∏ i ∈ s, (α i)⁻¹ :=
  sorry

/-- Definition 2.5.2 (4): if `α ∈ Z_n^*`, then the multiplicative inverse of the `k`-th power
`α ^ k` is `(α⁻¹) ^ k`; stated in the unit group `Z_n^*`, `(α ^ k)⁻¹ = (α⁻¹) ^ k`. -/
theorem zpow_inv_eq_inv_zpow {n : ℕ} (k : ℤ) (α : (ZMod n)ˣ) : (α ^ k)⁻¹ = (α⁻¹) ^ k :=
  sorry

/-- Definition 2.5.2 (4), companion spelling: the inverse of the `k`-th power `α ^ k` of a unit
`α ∈ Z_n^*` is written `α ^ (-k)`, `(α ^ k)⁻¹ = α ^ (-k)`, so that `α ^ k` is defined for every
integer `k`. -/
theorem zpow_inv_eq_zpow_neg {n : ℕ} (k : ℤ) (α : (ZMod n)ˣ) : (α ^ k)⁻¹ = α ^ (-k) :=
  sorry

end ZMod

-- Definition 2.5.2: canonical mathlib owners underlying the source's scalar-multiple, class
-- dictionary, scalar-identity, iteration and power/inverse clauses.
#check @zsmul_eq_mul
#check @zsmul_eq_mul'
#check @nsmul_eq_mul
#check @smul_neg
#check @neg_smul
#check @neg_smul_neg
#check @Int.cast_mul
#check @mul_smul
#check @smul_comm
#check @add_smul
#check @smul_add
#check @zero_smul
#check @ZMod.natCast_self
#check @List.prod_replicate
#check @Finset.sum_const
#check @Finset.prod_const
#check @Finset.prod_range_succ
#check @Finset.prod_range_zero
#check @Submonoid.prod_mem
#check @Finset.prod_inv_distrib
#check @pow_zero
#check @zpow_neg
#check @inv_zpow
#check @inv_pow
#check @Units.inv_pow_eq_pow_inv

end
