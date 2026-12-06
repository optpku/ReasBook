/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Example 13.4.1: the standard basis of `R^n`

Shoup, **Example 13.4.1** (printed as Example 13.27, Chapter 13, §13.4 "Linear independence and
bases"): for a ring `R` and the `R`-module `R^n`, the vectors `α_i` (a `1` in position `i` and `0`
elsewhere) form a basis of `R^n`, called the standard basis, and
`c_1 α_1 + ⋯ + c_n α_n = (c_1, …, c_n)`.

In Lean the module `R^n` is `Fin n → R` and the standard basis is mathlib's `Pi.basisFun R η`,
whose `i`-th vector is `Pi.single i 1`. The main entry below names that bundled basis and the
companion lemmas record the independence, spanning, entrywise, and linear-combination clauses of
the source.
-/

public section

universe u v

/-- Example 13.4.1 (Shoup, Example 13.27, §13.4): the standard basis of `R^n`, realized as
`Pi.basisFun R (Fin n)` on `Fin n → R`. Its `i`-th vector is `Pi.single i 1`, i.e. `1` in
position `i` and `0` elsewhere. -/
theorem standardBasis_basisFun (R : Type u) [Ring R] (n : ℕ) :
    ∃ b : Module.Basis (Fin n) R (Fin n → R), b = Pi.basisFun R (Fin n) :=
  ⟨Pi.basisFun R (Fin n), rfl⟩

/-- Example 13.4.1: the standard basis family of `R^η` is linearly independent over `R`. -/
theorem standardBasis_linearIndependent {R : Type u} [Semiring R] {η : Type v} [Finite η] :
    LinearIndependent R (Pi.basisFun R η) :=
  (Pi.basisFun R η).linearIndependent

/-- Example 13.4.1: the standard basis family of `R^η` spans `R^η` over `R`. -/
theorem standardBasis_span_eq_top {R : Type u} [Semiring R] {η : Type v} [Finite η] :
    Submodule.span R (Set.range (Pi.basisFun R η)) = ⊤ :=
  (Pi.basisFun R η).span_eq

/-- Example 13.4.1: the `i`-th vector `α_i` of the standard basis has a `1` in position `i` and is
zero everywhere else, i.e. `(α_i)_j = if j = i then 1 else 0`. -/
theorem standardBasis_apply {R : Type u} [Semiring R] {η : Type v} [Finite η] [DecidableEq η]
    (i j : η) : Pi.basisFun R η i j = if j = i then 1 else 0 :=
  by rw [Pi.basisFun_apply, Pi.single_apply]

/-- Example 13.4.1: `c_1 α_1 + ⋯ + c_n α_n = (c_1, …, c_n)` for the standard basis of `R^n`,
with `α_i` the `i`-th standard basis vector `Pi.basisFun R (Fin n) i`. -/
theorem standardBasis_linearCombination {R : Type u} [Ring R] {n : ℕ} (c : Fin n → R) :
    ∑ i, c i • Pi.basisFun R (Fin n) i = c :=
  by
    classical
    simpa using (pi_eq_sum_univ' c).symm

/-- Example 13.4.1: `Pi.basisFun R (Fin n)` is a `Module.Basis` of `R^n`. -/
noncomputable example (R : Type u) [Ring R] (n : ℕ) : Module.Basis (Fin n) R (Fin n → R) :=
  Pi.basisFun R (Fin n)

#check @Pi.basisFun
#check @Pi.basisFun_apply
#check @Pi.basisFun_repr
#check @Module.Basis.linearIndependent
#check @Module.Basis.span_eq
#check @pi_eq_sum_univ'
#check @Pi.single_apply
