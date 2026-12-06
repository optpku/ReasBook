/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Notation 6.1.9: finite products in an abelian group

Shoup, Notation 6.1.9 (§6.1). For elements `a₁, …, a_k` of a multiplicatively written abelian
group `G`, the source writes their product `a₁ ⋯ a_k` as `∏_{i = 1}^{k} aᵢ`, which is `1_G`
when `k = 0`, and records that `(∏_{i = 1}^{k} aᵢ)⁻¹ = ∏_{i = 1}^{k} aᵢ⁻¹`.

Translation. The finite product is the canonical `Finset.prod`, over the index range
`Finset.range k` for a `ℕ`-indexed family or equivalently over `Finset.univ : Finset (Fin k)`.
The empty convention is `Finset.prod_range_zero` / `Fin.prod_univ_zero`, the recursive step is
`Finset.prod_range_succ`, and the inverse law in the source orientation is
`Finset.prod_inv_distrib` (for `CommGroup G`, via `DivisionCommMonoid`), restated in
range-indexed form as `inv_prod_range`. The noncommutative counterpart reverses the factors,
as recorded by `List.prod_inv_reverse`. The source's own `∏_{i=1}^{k}` notation is owned by
the existing big-operator notation, so no new definition or alias is introduced.
-/

-- Notation 6.1.9 (1): for `a₁, …, a_k ∈ G` the iterated product is the canonical finite
-- product `Finset.prod`; `∏ i ∈ Finset.range k, a i` agrees with the product over `Fin k`.
#check Finset.prod_range

-- Notation 6.1.9 (1): the recursive step adding the last factor.
#check Finset.prod_range_succ

-- Notation 6.1.9 (2): the empty product convention: for `k = 0`,
-- `∏ k ∈ Finset.range 0, a k = 1_G`.
#check Finset.prod_range_zero

-- Notation 6.1.9 (2): the empty product convention indexed by `Fin 0`,
-- `∏ i : Fin 0, a i = 1_G`.
#check Fin.prod_univ_zero

-- Notation 6.1.9 (3): in an abelian group,
-- `(∏ x ∈ s, (a x)⁻¹) = (∏ x ∈ s, a x)⁻¹`.
#check Finset.prod_inv_distrib

-- Notation 6.1.9 (3): in a general (possibly noncommutative) group the inverse of a product
-- reverses the factors: `L.prod⁻¹ = (L.map (fun x ↦ x⁻¹)).reverse.prod`.
#check List.prod_inv_reverse

@[expose] public section

/-- Notation 6.1.9 (3), abelian case in source orientation: for a family `a : ℕ → G` in an
abelian group `G` and any `n : ℕ`, the inverse of `∏_{i = 1}^{n} aᵢ` is `∏_{i = 1}^{n} aᵢ⁻¹`. -/
theorem inv_prod_range {G : Type u} [CommGroup G] (a : ℕ → G) (n : ℕ) :
    (∏ i ∈ Finset.range n, a i)⁻¹ = ∏ i ∈ Finset.range n, (a i)⁻¹ :=
  sorry

end
