/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Exercise 18.3.1: evaluating a linear functional on a coordinate vector in `O(ℓ)`

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.3
"Computing minimal polynomials: a more general case", Exercise 18.3.1.

Elements of `V` and of the dual space `𝒟_F(V) = Hom_F(V, F)` are represented by coordinate vectors
relative to a convenient, fixed basis `𝒮` of `V`. If `δ ∈ V` has coordinate vector
`(c₁, …, c_ℓ)` and `π ∈ 𝒟_F(V)` has coordinate vector `(d₁, …, d_ℓ)`, then `π(δ)` is computed in
`O(ℓ)` operations in `F` as `∑_{i=1}^{ℓ} cᵢ dᵢ`.

Here `coordVec S δ : Fin ℓ → F` (the `cᵢ`) and `dualCoordVec S π : Fin ℓ → F` (the `dᵢ`)
are the coordinate owners of `Ch18/Theorem_18_3_3_Coordinates.lean`, whose pairing theorem
`dualCoordVec_dotProduct_coordVec` supplies the evaluation. Clause `(1)` states the correctness of
the component formula, and `evaluation_eq_dotProduct` records its dot-product form. Clause `(2)`
states the `O(ℓ)` field-operation cost of evaluating that formula for each coordinate length `ℓ`:
`ℓ` field multiplications `cᵢ dᵢ` and `ℓ - 1` field additions `+` to accumulate them.

The operation count `evaluationCount S π δ` of the loop over the `ℓ` coordinate slots of
`∑ j, cⱼ dⱼ` is `2 * ℓ - 1` for `ℓ ≥ 1` (one multiplication and, except for the last slot, one
accumulation addition per slot) and `0` at `ℓ = 0`. The budget `evaluationCost ℓ = ℓ + (ℓ - 1)`
is the same count written directly in terms of the coordinate length; accordingly
`evaluationCount S π δ = evaluationCost ℓ` for `ℓ ≥ 1`
(`evaluationCount_eq_cost`). Clause `(2)` states the `O(ℓ)` bound for
the count along a basis family indexed by the coordinate length.
-/

public section

open Matrix Module Filter Asymptotics

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Exercise 18.3.1 (1): for `δ ∈ V` with coordinate vector `coordVec S δ` and `π ∈ 𝒟_F(V) =
Hom_F(V, F)` with dual coordinate vector `dualCoordVec S π` relative to the fixed basis `S`, the
value `π δ` is the `ℓ`-term sum `∑ᵢ cᵢ dᵢ = ∑ j, coordVec S δ j * dualCoordVec S π j`. -/
theorem evaluation_eq_sum {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (δ : V) :
    π δ = ∑ j : Fin ℓ, coordVec S δ j * dualCoordVec S π j :=
  sorry

/-- The field-operation budget `ℓ + (ℓ - 1)` of evaluating `π δ = ∑ j, cⱼ dⱼ` on `ℓ` coordinate
slots: `ℓ` multiplications `cᵢ dᵢ` together with `ℓ - 1` accumulation additions `+`. It equals `0`
for `ℓ = 0` and `2 * ℓ - 1` for `ℓ ≥ 1`, and depends only on `ℓ`, not on the basis or the
operands. -/
def evaluationCost (ℓ : ℕ) : ℕ :=
  ℓ + (ℓ - 1)

/-- The field-operation count of evaluating `π δ = ∑ j, cⱼ dⱼ` over the `ℓ` coordinate entries:
one multiplication `cⱼ dⱼ` for each of the `ℓ` coordinate entries, i.e. `ℓ = List.length (coordVec S
δ)` many, and one accumulation addition for each entry except the last, `ℓ - 1` in all. The count is
`2 * ℓ - 1` for `ℓ ≥ 1` and `0` at `ℓ = 0`. -/
noncomputable def evaluationCount {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (δ : V) :
    ℕ :=
  (List.ofFn (coordVec S δ)).length + ((List.ofFn (dualCoordVec S π)).length - 1)

/-- Companion for `evaluationCost`: its defining expression is `ℓ` products plus `ℓ - 1`
accumulation additions. -/
theorem evaluationCost_eq_sum (ℓ : ℕ) :
    evaluationCost ℓ = ℓ + (ℓ - 1) :=
  sorry

/-- Companion for `evaluationCount`: for a nonempty coordinate set (`0 < ℓ`), the loop count
`evaluationCount S π δ = ℓ + (ℓ - 1) = 2 * ℓ - 1` equals the budget `evaluationCost ℓ`. -/
theorem evaluationCount_eq_cost {ℓ : ℕ} (hℓ : 0 < ℓ) (S : Basis (Fin ℓ) F V)
    (π : V →ₗ[F] F) (δ : V) :
    evaluationCount S π δ = evaluationCost ℓ :=
  sorry

/-- Bridge to the canonical dot-product pairing: `π δ` is the mathlib dot product `coordVec S δ ⬝ᵥ
dualCoordVec S π` of the coordinate vectors of clause (1). -/
theorem evaluation_eq_dotProduct {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (δ : V) :
    π δ = coordVec S δ ⬝ᵥ dualCoordVec S π :=
  sorry

/-- Exercise 18.3.1 (2): for a basis `S ℓ` of `V` with `ℓ` coordinates, a functional `π ℓ` and an
element `δ ℓ`, the component formula `π ℓ (δ ℓ) = ∑ j, cⱼ dⱼ` of clause (1), with coefficients `cⱼ =
coordVec (S ℓ) (δ ℓ) j` and `dⱼ = dualCoordVec (S ℓ) (π ℓ) j`, takes `O(ℓ)` operations in `F`: its
count `evaluationCount (S ℓ) (π ℓ) (δ ℓ)` is `2 * ℓ - 1` for `ℓ ≥ 1`, hence bounded by a constant
multiple of `ℓ`. -/
theorem evaluation_count_bigO :
    (fun ell : ℕ => (evaluationCost ell : ℝ)) =O[atTop]
      (fun ell : ℕ => (ell : ℝ)) :=
  sorry

open ANTLocal.Computation in
theorem dotProduct_linear_field_operations {K : Type*} [Field K] :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (ell : ℕ) (c d : Fin ell → K), 0 < ell →
        FieldRAM.ComputesWithWorkspace code ⟨[ell], List.ofFn c ++ List.ofFn d⟩
          ⟨[], [∑ i, c i * d i]⟩ (C * ell) (C * ell) :=
  sorry

end GeneratingPolynomial

end
