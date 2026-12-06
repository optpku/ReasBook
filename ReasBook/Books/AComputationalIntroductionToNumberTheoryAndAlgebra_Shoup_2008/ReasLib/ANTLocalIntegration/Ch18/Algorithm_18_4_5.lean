/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Algorithm_18_4_5_Core
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM

/-!
# Algorithm 18.4.5: the sparse row-kernel problem of §18.4

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.4
"Solving sparse linear systems", Algorithm 18.4.5.

Given an `ℓ × (ℓ − 1)` matrix `A` over a finite field `F` with `ℓ^{1+o(1)}` nonzero entries one
must find a nonzero row vector `v ∈ F^{1×ℓ}` with `vA = 0`. The reduction augments `A` by one
zero column to an `ℓ × ℓ` matrix `A′` and takes the `F`-linear endomorphism `τ(γ) = γA′` of
`V = F^{1×ℓ}`; a nonzero `γ` with `τ(γ) = 0` is a solution of the original problem.

The construction of `A′`, the row action `τ`, the kernel identity, the existence of a nonzero
solution, and the deterministic sampling vector `β = (0, …, 0, 1)` live in
`Ch18.Algorithm_18_4_5_Core`; the entries below are the source-facing statements. The
existence statement is purely algebraic and does not use that `F` is finite. The expected-cost
claim of `ℓ^{2+o(1)}` operations in `F` and space for `ℓ^{1+o(1)}` elements is a statement about
the Algorithm MP cost model of the previous items and is not re-owned here.

The source's assertion that `β` is "clearly not in the image of `τ`" requires the zero column to
be the evaluated (last) coordinate; hence the remark is stated under the explicit hypothesis that
the last column of `A` is zero, which makes the last column of `A′` zero.
-/

public section

open Matrix

universe u

namespace SparseRowKernel

/-- Algorithm 18.4.5 (1): a row vector `γ` lies in the kernel of the augmented row map
`τ(γ) = γA′` exactly when `γA = 0`, so nonzero kernel vectors of `τ` solve the original
sparse row-kernel problem. -/
theorem Algorithm_18_4_5 (F : Type u) [Field F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin (ℓ - 1)) F) (hℓ : 1 < ℓ) (γ : rowRank F ℓ) :
    γ ∈ LinearMap.ker (rowAction A) ↔ γ ᵥ* A = 0 :=
  sorry

/-- Algorithm 18.4.5 (2): for `ℓ ≥ 2` every `ℓ × (ℓ − 1)` matrix `A` admits a nonzero row
vector `v ∈ F^{1×ℓ}` with `vA = 0`. -/
theorem Algorithm_18_4_5_exists_solution (F : Type u) [Field F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin (ℓ - 1)) F) (hℓ : 1 < ℓ) :
    ∃ v : rowRank F ℓ, v ≠ 0 ∧ v ᵥ* A = 0 :=
  sorry

/-- Algorithm 18.4.5 (3): with the appended zero column, the deterministic choice
`β = (0, …, 0, 1)` is not in the image of `τ(γ) = γA′`, so it can be used as the "good" `β`
of Algorithm MP without randomization. -/
theorem Algorithm_18_4_5_lastStandardBasis_not_mem_range (F : Type u) [Field F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin (ℓ - 1)) F) (hℓ : 1 < ℓ) :
    lastStandardBasis F ℓ hℓ ∉ LinearMap.range (rowAction A) :=
  sorry

end SparseRowKernel

end

public section
namespace SparseRowKernel
open ANTLocal.Computation
open scoped ENNReal

/-- Each sparse entry gives a row, a column and a nonzero coefficient. -/
abbrev SparseEntry (F : Type*) (ℓ : ℕ) := Fin ℓ × Fin (ℓ - 1) × F

def SparseEntryListRepresents {F : Type*} [Field F] {ℓ : ℕ}
    (entries : List (SparseEntry F ℓ)) (A : Matrix (Fin ℓ) (Fin (ℓ - 1)) F) : Prop :=
  (entries.map fun e => (e.1, e.2.1)).Nodup ∧
  (∀ e ∈ entries, e.2.2 ≠ 0) ∧
  ∀ i j, A i j = ((entries.filter fun e => e.1 = i ∧ e.2.1 = j).map
    fun e => e.2.2).sum

/-- The augmented action has O(ℓ+s) operations per evaluation for s sparse entries.
    Together with the O(ℓ) expected applications of τ, the actual algorithm uses
    O(ℓ²+ℓs) expected operations and O(ℓ+s) field cells. -/
theorem sparseKernelActualProgram :
    ∃ (code : RandomFieldRAM.Program) (K : ℕ), 0 < K ∧
      ∀ (F : Type*) [Field F] [Fintype F] (ℓ : ℕ), 1 < ℓ →
        ∀ (A : Matrix (Fin ℓ) (Fin (ℓ - 1)) F) (entries : List (SparseEntry F ℓ)),
          SparseEntryListRepresents entries A →
          RandomFieldRAM.LasVegasWithin code
            ⟨[ℓ, entries.length] ++ (entries.map fun e => [e.1.val, e.2.1.val]).flatten,
              entries.map fun e => e.2.2⟩
            (fun out => ∃ v : Fin ℓ → F, v ≠ 0 ∧ Matrix.vecMul v A = 0 ∧
              out.naturals = [] ∧ out.fields = List.ofFn v)
            (K * (ℓ^2 + ℓ * entries.length)) (K * (ℓ + entries.length)) := by sorry

end SparseRowKernel
end
