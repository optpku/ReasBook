/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Remark 2.5.1: distributivity for sums of residue classes

For all residue classes `α₁, …, α_k, β₁, …, β_ℓ ∈ Z_n` (the residue ring `Z_n` realized as
`ZMod n`), the distributive property implies

`(α₁ + ⋯ + α_k) (β₁ + ⋯ + β_ℓ) = ∑_{1 ≤ i ≤ k, 1 ≤ j ≤ ℓ} α_i β_j`.

The source's additive indices `1 ≤ i ≤ k` and `1 ≤ j ≤ ℓ` are realized by `Finset.univ` over
`Fin k` and `Fin ℓ`, and the double sum `∑_{i,j} α_i β_j` is the nested sum `∑ i, ∑ j, α i * β j`.

This is the residue-ring instance of the general finite distributivity law, which holds in any
`NonUnitalNonAssocSemiring`: `Finset.sum_mul_sum` states
`(∑ i ∈ s, f i) * (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, f i * g j` for arbitrary finite index sets,
and `Fintype.sum_mul_sum` is its finite-type form. The canonical owners stay in mathlib, and the
source presentation is preserved below by checking those owners at the complete type of the source
equality, read with `α i : ZMod n` and `β j : ZMod n` indexed by `Fin k` and `Fin ℓ`.

See also the one-sided factorisations `Finset.sum_mul` (`(∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a`)
and `Finset.mul_sum` (`a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`), from which the two-sided law is
built.
-/

public section

open Finset

/-
Remark 2.5.1: for all residue classes `α₁, …, α_k, β₁, …, β_ℓ ∈ Z_n`, the distributive property
implies `(α₁ + ⋯ + α_k) (β₁ + ⋯ + β_ℓ) = ∑_{1 ≤ i ≤ k, 1 ≤ j ≤ ℓ} α_i β_j`.
-/
#check (Finset.sum_mul_sum :
  ∀ {ι κ R : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι) (t : Finset κ)
    (f : ι → R) (g : κ → R), (∑ i ∈ s, f i) * ∑ j ∈ t, g j = ∑ i ∈ s, ∑ j ∈ t, f i * g j)
#check (Fintype.sum_mul_sum :
  ∀ {ι κ R : Type*} [Fintype ι] [Fintype κ] [NonUnitalNonAssocSemiring R] (f : ι → R) (g : κ → R),
    (∑ i, f i) * ∑ j, g j = ∑ i, ∑ j, f i * g j)
#check (Fintype.sum_mul_sum :
  ∀ {k ℓ n : ℕ} (α : Fin k → ZMod n) (β : Fin ℓ → ZMod n),
    (∑ i, α i) * (∑ j, β j) = ∑ i, ∑ j, α i * β j)

end
