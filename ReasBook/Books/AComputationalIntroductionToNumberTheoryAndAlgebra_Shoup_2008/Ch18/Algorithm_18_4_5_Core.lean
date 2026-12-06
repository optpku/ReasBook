/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The sparse row-kernel reduction of Algorithm 18.4.5

For an `ℓ × (ℓ − 1)` matrix `A` over a field `F`, Algorithm 18.4.5 augments `A` by one zero
column to an `ℓ × ℓ` matrix `A′` and considers the endomorphism `τ(γ) = γA′` of the row space
`V = F^{1×ℓ}`. This module records the augmentation `augment`, the row action `rowAction`, the
kernel identity, the existence of a nonzero solution, and the deterministic sampling vector
`β = (0, …, 0, 1)`.

The row space `F^{1×ℓ}` is represented as `Fin ℓ → F` and the row product `γA′` is mathlib's
`Matrix.vecMul`. The augmented matrix `augment A` is an `ℓ × ℓ` matrix indexed by `Fin k` on
both sides; on the columns with `(j : ℕ) < k - 1` it agrees with `A`, and in particular its last
column `Fin.last (k - 1)` is zero.
-/

public section

open Matrix

namespace SparseRowKernel

universe u

variable {F : Type u} [Field F]
variable {k : ℕ}

/-- The row space `V = F^{1×ℓ}` of Algorithm 18.4.5, row vectors with `ℓ` entries. -/
abbrev rowRank (F : Type u) [Field F] (k : ℕ) : Type u := Fin k → F

/-- The augmentation `A ↦ A′` of Algorithm 18.4.5: append a zero column to the `k × (k − 1)`
matrix `A`, obtaining a `k × k` matrix whose last column vanishes and whose remaining columns
agree with `A` on `Fin.castSucc`. -/
def augment (A : Matrix (Fin k) (Fin (k - 1)) F) : Matrix (Fin k) (Fin k) F :=
  fun i j ↦ if h : (j : ℕ) < k - 1 then A i ⟨j, h⟩ else 0

/-- Value rule for the augmentation: on the original columns, `A′` agrees with `A`. -/
theorem augment_apply_castSucc (A : Matrix (Fin k) (Fin (k - 1)) F) (hk : 1 < k)
    (i : Fin k) (j : Fin (k - 1)) :
    augment A i ⟨j, by omega⟩ = A i j :=
  sorry

/-- Value rule for the augmentation: the supplementary last column of `A′` is zero. -/
theorem augment_apply_last (A : Matrix (Fin k) (Fin (k - 1)) F) (hk : 1 ≤ k) (i : Fin k) :
    augment A i ⟨k - 1, by omega⟩ = 0 :=
  sorry

/-- The endomorphism `τ(γ) = γA′` of Algorithm 18.4.5, acting on the row space
`V = F^{1×ℓ}` by right multiplication with the augmented matrix `A′`. -/
def rowAction (A : Matrix (Fin k) (Fin (k - 1)) F) : Module.End F (rowRank F k) :=
  (augment A).vecMulLinear.restrictScalars F

/-- Application rule for `τ`: `rowAction A γ` is the row product `γ ᵥ* A′` of `γ` with the
augmented matrix `A′`, read as a row vector. -/
theorem rowAction_apply (A : Matrix (Fin k) (Fin (k - 1)) F) (γ : rowRank F k) :
    rowAction A γ = γ ᵥ* augment A :=
  sorry

/-- Algorithm 18.4.5, kernel identity: a row vector `γ` is annihilated by `τ(γ) = γA′` exactly
when `γA = 0`. The supplementary zero column does not contribute to the row product, so the
equivalence holds for every `γ`, including `γ = 0`. -/
theorem ker_rowAction_iff (A : Matrix (Fin k) (Fin (k - 1)) F) (hk : 1 < k)
    (γ : rowRank F k) :
    γ ∈ LinearMap.ker (rowAction A) ↔ γ ᵥ* A = 0 :=
  sorry

/-- Algorithm 18.4.5, existence clause: for `k = ℓ ≥ 2` every `ℓ × (ℓ − 1)` matrix `A` admits a
nonzero row vector `v ∈ F^{1×ℓ}` with `vA = 0`. Equivalently, the augmented row map `τ` is not
injective, so a nonzero `γ` with `τ(γ) = 0` supplies the solution by the kernel identity. -/
theorem exists_ne_zero_vecMul_eq_zero (A : Matrix (Fin k) (Fin (k - 1)) F) (hk : 1 < k) :
    ∃ v : rowRank F k, v ≠ 0 ∧ v ᵥ* A = 0 :=
  sorry

/-- The deterministic sampling vector `β = (0, …, 0, 1)` of Algorithm 18.4.5: the last standard
basis vector of the row space `V = F^{1×ℓ}`. -/
def lastStandardBasis (F : Type u) [Field F] (k : ℕ) (hk : 1 < k) : rowRank F k :=
  fun i ↦ if (i : ℕ) = k - 1 then (1 : F) else 0

/-- Value rule for `lastStandardBasis`: the last coordinate of `β = (0, …, 0, 1)` is one. -/
theorem lastStandardBasis_apply_last (k : ℕ) (hk : 1 < k) :
    lastStandardBasis F k hk ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos⟩ = 1 :=
  sorry

/-- The augmented matrix `A′` has zero last column, so every row product with `A′` has zero
last coordinate. -/
theorem augment_apply_lastCol_apply (A : Matrix (Fin k) (Fin (k - 1)) F) (hk : 1 ≤ k)
    (γ : rowRank F k) :
    (γ ᵥ* augment A) ⟨k - 1, by omega⟩ = 0 :=
  sorry

/-- Algorithm 18.4.5, side remark with the appended zero column: the deterministic choice `β = (0, …, 0, 1)` is not in the image of `τ(γ) = γA′`, because
every vector in the image has last coordinate `0` while `β` has last coordinate `1`. -/
theorem lastStandardBasis_not_mem_range (A : Matrix (Fin k) (Fin (k - 1)) F) (hk : 1 < k) :
    lastStandardBasis F k hk ∉ LinearMap.range (rowAction A) :=
  sorry

end SparseRowKernel

end
