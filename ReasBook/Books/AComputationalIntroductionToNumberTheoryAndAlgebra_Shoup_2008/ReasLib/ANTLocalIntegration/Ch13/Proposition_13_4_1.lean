/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Proposition 13.4.1: duplicated entries of a family are linearly dependent

Shoup, **Proposition 13.4.1**: the family `{α_i}_{i = 1}^n` may contain duplicates, in which case
it is linearly dependent (unless `R` is trivial). Indeed, if `α_1 = α_2`, then setting `c_1 := 1`,
`c_2 := -1` and `c_3 := ⋯ := c_n := 0` gives the linear relation `∑ i, c_i α_i = 0_M`.

The source's finite ordered family `{α_i}_{i = 1}^n` is represented by a function `v : ι → M` on an
arbitrary finite index type, matching Definition 13.4.1's permission to use any finite index set;
the case of `Fin n` is the immediate specialization. The qualifier "unless `R` is trivial" is
encoded by the hypothesis `[Nontrivial R]`, without which every coefficient family over the zero
ring vanishes. Being linearly dependent is `¬ LinearIndependent R v`, as in Definition 13.4.1.
-/

public section

noncomputable section

universe u v w

variable {R : Type u} {M : Type v} {ι : Type w}
variable [Fintype ι]

/-- Proposition 13.4.1: if a finite family `v : ι → M` has two equal entries `v i = v j` at
distinct indices `i ≠ j`, and `R` is nontrivial, then the family is linearly dependent over `R`.
The source's ordered family `{α_i}_{i = 1}^n` is represented by an arbitrary finite index type
`ι`. -/
theorem not_linearIndependent_of_eq [Ring R] [AddCommMonoid M] [Module R M] [Nontrivial R]
    (v : ι → M) {i j : ι} (h_eq : v i = v j) (h_ne : i ≠ j) :
    ¬ LinearIndependent R v :=
  fun independent => h_ne (independent.injective h_eq)

/-- Companion to Proposition 13.4.1: the coefficient function attached to the equal entries
`i` and `j`, with value `1` at `i`, `-1` at `j`, and `0` elsewhere. This is the source's choice
`c_1 := 1`, `c_2 := -1`, `c_3 := ⋯ := c_n := 0`. -/
noncomputable def duplicateCoeff (R : Type u) [Ring R] (i j : ι) [DecidableEq ι] :
    ι →₀ R :=
  Finsupp.single i 1 - Finsupp.single j 1

/-- Companion to Proposition 13.4.1: the coefficient function of two distinct duplicated indices
takes the value `1` at the first index. -/
theorem duplicateCoeff_apply_i [Ring R] [DecidableEq ι]
    {i j : ι} (h_ne : i ≠ j) : duplicateCoeff R i j i = 1 :=
  by
  simp [duplicateCoeff, h_ne.symm]

/-- Companion to Proposition 13.4.1: the coefficient function of two distinct duplicated indices
takes the value `-1` at the second index. -/
theorem duplicateCoeff_apply_j [Ring R] [DecidableEq ι]
    {i j : ι} (h_ne : i ≠ j) : duplicateCoeff R i j j = -1 :=
  by
  simp [duplicateCoeff, h_ne]

/-- Companion to Proposition 13.4.1: the coefficient function of two distinct duplicated indices
is supported exactly on the pair `{i, j}`. -/
theorem duplicateCoeff_support {R : Type u} [Ring R] [Nontrivial R]
    {ι : Type w} [DecidableEq ι] {i j : ι} (h_ne : i ≠ j) :
    (duplicateCoeff R i j).support = {i, j} :=
  by
  ext k
  by_cases hi : k = i
  · subst k
    simp [duplicateCoeff, h_ne]
  by_cases hj : k = j
  · subst k
    simp [duplicateCoeff, h_ne]
  simp [duplicateCoeff, hi, hj]

/-- Companion to Proposition 13.4.1: the coefficient function of two distinct duplicated indices
is nonzero, so it witnesses the linear dependence. -/
theorem duplicateCoeff_ne_zero {R : Type u} [Ring R] [Nontrivial R]
    {ι : Type w} [DecidableEq ι] {i j : ι} (h_ne : i ≠ j) :
    duplicateCoeff R i j ≠ 0 :=
  by
  intro hzero
  have h := congrArg (fun f : ι →₀ R => f i) hzero
  simpa [duplicateCoeff, h_ne.symm] using h

/-- Companion to Proposition 13.4.1: the explicit source relation `1 · α_i + (-1) · α_j = 0_M`
obtained by applying the coefficient function of the equal entries `i` and `j`. -/
theorem linearCombination_duplicateCoeff [Ring R]
    [AddCommMonoid M] [Module R M] [Nontrivial R] [DecidableEq ι] {i j : ι} (v : ι → M)
    (h_eq : v i = v j) (h_ne : i ≠ j) :
    Finsupp.linearCombination R v (duplicateCoeff R i j) = 0 :=
  by
  have coeff : duplicateCoeff R i j = Finsupp.single i 1 + Finsupp.single j (-1) := by
    rw [duplicateCoeff, sub_eq_add_neg, Finsupp.single_neg]
  rw [coeff, map_add, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, h_eq, ← add_smul, add_neg_cancel, zero_smul]

end
