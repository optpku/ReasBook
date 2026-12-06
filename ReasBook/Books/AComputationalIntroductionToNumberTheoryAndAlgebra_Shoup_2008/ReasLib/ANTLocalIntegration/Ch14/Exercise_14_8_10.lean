/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_10_Incidence
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Exercise 14.8.10: a pairwise independent hash family has at least `|S|` keys

Shoup Exercise 14.23 (Chapter 14, §14.6). Let `{Φ_r}_{r ∈ R} : S → T` be a pairwise independent
family of hash functions (§8.7) with finite `R`, `S`, `T` and `|T| ≥ 2`. Setting
`n = |S|`, `m = |T|`, `ℓ = |R|`, enumerating `R = {r_1, …, r_ℓ}` and `S = {s_1, …, s_n}`, and
assuming without loss of generality that `T` is realized as a set of non-zero reals summing to zero,
form the matrix `A ∈ ℝ^{n × ℓ}` with `A i j = Φ_{r_j}(s_i)`.

The exercise has two clauses:

* `Exercise 14.8.10 (1)`: the rows `{Row_i(A)}_{i=1}^n` form a pairwise orthogonal family of
  non-zero vectors;
* `Exercise 14.8.10 (2)`: hence `ℓ ≥ n`, i.e. `|R| ≥ |S|`.

The matrix `A` is the incidence matrix owned by `Ch14/Exercise_14_8_10_Incidence.lean`. Pairwise
independence is the project predicate `HashFamily.IsPairwiseIndependent` of
`Ch8/Exercise_8_7_1_HashFamily.lean`; the "without loss of generality" realization of `T` as
faithfully embedded non-zero reals summing to zero is an explicit embedding `w : T → ℝ` with
`Function.Injective w`, `∀ t, w t ≠ 0` and `∑ t, w t = 0` (e.g. `T = {1, …, m - 1, -m(m - 1)/2}`).
The source hypotheses `|S| ≥ 1` and `|T| ≥ 2` are carried as explicit `Nonempty S` and
`2 ≤ Fintype.card T` assumptions; they exclude the degenerate case `R = ∅`, where the counting law
is vacuous.
-/

public section

open Matrix

universe u v w

namespace HashFamily

variable {R : Type u} {T : Type w} [Fintype R] [Fintype T] [Nonempty R]

/-- The Gram matrix of the rows of the incidence matrix `A` of a pairwise independent hash family is
`|R|` times the identity: `A * Aᵀ = |R| • 1`. This unlabeled helper records the row pairings
`Row_i(A) ⬝ᵥ Row_{i'}(A) = |R|` for `i = i'` and `= 0` otherwise. -/
theorem row_gram_eq_card_smul_one {S : Type v} [DecidableEq T] {Φ : R → S → T}
    (h : IsPairwiseIndependent Φ) {w : T → ℝ}
    (hw : Function.Injective w) (hw0 : ∀ t, w t ≠ 0) (hwsum : ∑ t, w t = 0)
    (hT : 2 ≤ Fintype.card T) {n ℓ : ℕ} (r : Fin ℓ ≃ R) (s : Fin n → S)
    (hs : Function.Injective s) (hn : 1 < n) :
    incidenceMatrix Φ w (fun j => r j) s * (incidenceMatrix Φ w (fun j => r j) s)ᵀ =
      ((Fintype.card R : ℝ) / (Fintype.card T : ℝ) * ∑ t, (w t) ^ 2) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := sorry

/-- Exercise 14.8.10 (1) (orthogonality): for a pairwise independent hash family `Φ : R → S → T`
with `|T| ≥ 2`, faithfully realized in `ℝ` by an embedding `w`, the rows of its incidence matrix
`A` — with `A i j = w (Φ (r j) (s i))` — are pairwise orthogonal: `Row_i(A) ⬝ᵥ Row_{i'}(A) = 0`
for distinct rows `i ≠ i'`. The distinctness of the inputs `s_i` is the injectivity of the
enumeration `s : Fin n → S`, and the non-empty set `S` together with the counting law forces
`|R| > 0`. -/
theorem rows_orthogonal {S : Type v} [DecidableEq T] [Nonempty S] {Φ : R → S → T}
    (h : IsPairwiseIndependent Φ) {w : T → ℝ}
    (hw : Function.Injective w) (hw0 : ∀ t, w t ≠ 0) (hwsum : ∑ t, w t = 0)
    (hT : 2 ≤ Fintype.card T) {n ℓ : ℕ} (r : Fin ℓ ≃ R) (s : Fin n → S)
    (hs : Function.Injective s) :
    Pairwise (fun i i' : Fin n ↦
        (incidenceMatrix Φ w (fun j => r j) s).row i ⬝ᵥ (incidenceMatrix Φ w (fun j => r j) s).row i' = 0) := sorry

/-- Exercise 14.8.10 (1) (non-vanishing): for a pairwise independent hash family `Φ : R → S → T`
with `|T| ≥ 2`, faithfully realized in `ℝ` by an embedding `w`, every row of the incidence matrix
`A` — with `A i j = w (Φ (r j) (s i))` — is non-zero. -/
theorem rows_ne_zero {S : Type v} [DecidableEq T] [Nonempty S] {Φ : R → S → T}
    (h : IsPairwiseIndependent Φ) {w : T → ℝ}
    (hw : Function.Injective w) (hw0 : ∀ t, w t ≠ 0) (hwsum : ∑ t, w t = 0)
    (hT : 2 ≤ Fintype.card T) {n ℓ : ℕ} (r : Fin ℓ ≃ R) (s : Fin n → S)
    (hs : Function.Injective s) :
    ∀ i : Fin n, (incidenceMatrix Φ w (fun j => r j) s).row i ≠ 0 := sorry

/-- Linear independence of the rows of the incidence matrix, obtained from their pairwise
orthogonality and non-vanishing; an unlabeled helper for the cardinality bound `|S| ≤ |R|`. -/
theorem rows_linearIndependent {S : Type v} [DecidableEq T] [Nonempty S] {Φ : R → S → T}
    (h : IsPairwiseIndependent Φ) {w : T → ℝ}
    (hw : Function.Injective w) (hw0 : ∀ t, w t ≠ 0) (hwsum : ∑ t, w t = 0)
    (hT : 2 ≤ Fintype.card T) {n ℓ : ℕ} (r : Fin ℓ ≃ R) (s : Fin n → S)
    (hs : Function.Injective s) :
    LinearIndependent ℝ (fun i : Fin n ↦ (incidenceMatrix Φ w (fun j => r j) s).row i) := sorry

/-- Exercise 14.8.10 (2): a pairwise independent hash family `Φ : R → S → T` with `|T| ≥ 2`,
finite non-empty `S` and a faithful real realization `w` of `T` satisfies `|S| ≤ |R|`. The real
realization `w` together with `Function.Injective w`, `∀ t, w t ≠ 0`, `∑ t, w t = 0` and the
injective enumeration `s : Fin (card S) → S` encode the "without loss of generality" hypotheses of
the exercise. The key type `R` is assumed nonempty, and `S` nonempty, ruling out the degenerate
case `R = ∅` in which the counting law is vacuous. -/
theorem card_le_card {S : Type v} [Fintype S] [Nonempty S] [DecidableEq T] {Φ : R → S → T}
    (h : IsPairwiseIndependent Φ) {w : T → ℝ}
    (hw : Function.Injective w) (hw0 : ∀ t, w t ≠ 0) (hwsum : ∑ t, w t = 0)
    (hT : 2 ≤ Fintype.card T)
    (r : Fin (Fintype.card R) ≃ R) (s : Fin (Fintype.card S) → S) (hs : Function.Injective s) :
    Fintype.card S ≤ Fintype.card R := sorry


/-- A centered nonzero labeling of the finite target set by real values. -/
theorem exists_centered_nonzero_weights (hT : 2 ≤ Fintype.card T) :
    ∃ w : T → ℝ, Function.Injective w ∧ (∀ t, w t ≠ 0) ∧ ∑ t, w t = 0 := by sorry

/-- Printed Exercise 14.23, with no extra weight or enumeration assumptions. -/
theorem pairwiseIndependent_card_bound {S : Type v} [Fintype S] [DecidableEq T]
    {Φ : R → S → T} (h : IsPairwiseIndependent Φ) (hT : 2 ≤ Fintype.card T) :
    Fintype.card S ≤ Fintype.card R := by sorry

end HashFamily

end

-- Canonical anchors reused by the statement: the row/entry access of a matrix, the real dot
-- product, the matrix product entry rule, the project owner of pairwise independence together with
-- its counting specification, and the cardinality anchor `card ≤ card` for a linear independent
-- family.
#check @Matrix.row
#check @Matrix.row_apply
#check @dotProduct
#check @Matrix.mul_apply
#check @HashFamily.IsPairwiseIndependent
#check @HashFamily.isPairwiseIndependent_iff
#check @HashFamily.incidenceMatrix
#check @HashFamily.incidenceMatrix_apply
#check @Module.Basis.card_le_card_of_linearIndependent
#check @linearIndependent_of_ne_zero_of_inner_eq_zero
