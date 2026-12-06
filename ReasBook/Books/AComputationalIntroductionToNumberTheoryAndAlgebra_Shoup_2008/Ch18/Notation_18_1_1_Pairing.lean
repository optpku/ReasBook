/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_2
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Finsupp.Basic

/-!
# The pairing `g ⋆ Ψ` (Shoup, §18.1, Notation 18.1.1)

Let `F` be a field, `V` an `F`-vector space and `Ψ : ℕ → V` a sequence in `V`. For a polynomial
`g = ∑_{j≤k} aⱼ Xʲ` Shoup defines `g ⋆ Ψ := ∑_{j≤k} aⱼ • αⱼ`.

The canonical owner is the finitely supported coefficient pairing `starCore`, built from
mathlib's `Finsupp.linearCombination`; the polynomial specialization `star` composes it with the
canonical coefficient map `Polynomial.toFinsupp`. The source's degree-`k` sum is recovered by the
finite-sum bridge `star_eq_sum_range`, so the literal textbook presentation is a theorem rather
than a restriction of the data owner.
-/

public section

open Polynomial

namespace GeneratingPolynomial

universe u v

variable {R : Type u} {V : Type v} [Semiring R] [Nontrivial R] [AddCommMonoid V] [Module R V]

/-- The polynomial-sequence pairing `∑ aⱼ • Ψ j` on finitely supported coefficient data: for a
finitely supported family `l : ℕ →₀ R` this is the linear combination `Finsupp.linearCombination
R Ψ l`. It is the coefficient-level owner of Shoup's `g ⋆ Ψ`. -/
noncomputable def starCore (R : Type u) {V : Type v} [Semiring R] [Nontrivial R]
    [AddCommMonoid V] [Module R V] (Ψ : ℕ → V) (l : ℕ →₀ R) : V :=
  Finsupp.linearCombination R Ψ l

/-- Unfolding companion for `starCore`: the pairing is the linear combination of the sequence
over the finitely supported coefficients. -/
theorem starCore_def (Ψ : ℕ → V) (l : ℕ →₀ R) :
    starCore R Ψ l = Finsupp.linearCombination R Ψ l :=
  sorry

/-- Evaluation companion for `starCore`: it is the finite sum `∑ j ∈ l.support, l j • Ψ j`. -/
theorem starCore_apply (Ψ : ℕ → V) (l : ℕ →₀ R) :
    starCore R Ψ l = l.sum fun j a ↦ a • Ψ j :=
  sorry

/-- Generator law for `starCore`: a single coefficient `c` at index `j` pairs to `c • Ψ j`. -/
theorem starCore_single (j : ℕ) (c : R) (Ψ : ℕ → V) :
    starCore R (V := V) Ψ (Finsupp.single j c) = c • Ψ j :=
  sorry

/-- The pairing `g ⋆ Ψ` of Shoup's Notation 18.1.1: the polynomial `g ∈ R[X]` acts on the
sequence `Ψ : ℕ → V` by `g ⋆ Ψ = ∑_{j} (g.coeff j) • Ψ j`, a finite sum over the coefficients of
`g`. It is the coefficient-support pairing `starCore` applied to `g.toFinsupp`. -/
noncomputable def star (g : R[X]) (Ψ : ℕ → V) : V :=
  starCore R Ψ g.toFinsupp.coeff

/-- Unfolding companion for `star`: the pairing is `starCore` of the coefficient Finsupp of `g`. -/
theorem star_def (g : R[X]) (Ψ : ℕ → V) :
    star g Ψ = starCore R Ψ g.toFinsupp.coeff :=
  sorry

/-- Evaluation companion for `star`: the pairing depends only on the coefficient data of `g`
through the finitely supported sum `∑ j ∈ g.toFinsupp.support, g.coeff j • Ψ j`. -/
theorem star_apply_coeffs (g : R[X]) (Ψ : ℕ → V) :
    star g Ψ = g.toFinsupp.coeff.sum fun j a ↦ a • Ψ j :=
  sorry

/-- Linearity of `starCore` in the coefficient carrier: the pairing is the linear map
`Finsupp.linearCombination R Ψ`. -/
theorem starCore_eq_linearCombination (Ψ : ℕ → V) :
    (starCore R (V := V)) Ψ = Finsupp.linearCombination R Ψ :=
  sorry

/-- Additivity of `starCore` in the coefficient data. -/
theorem starCore_add (l l' : ℕ →₀ R) (Ψ : ℕ → V) :
    starCore R Ψ (l + l') = starCore R Ψ l + starCore R Ψ l' :=
  sorry

/-- Scalar-linearity of `starCore` in the coefficient data. -/
theorem starCore_smul (c : R) (l : ℕ →₀ R) (Ψ : ℕ → V) :
    starCore R Ψ (c • l) = c • starCore R Ψ l :=
  sorry

/-- Additivity of the pairing `g ⋆ Ψ` in the polynomial `g`. -/
theorem star_add (g h : R[X]) (Ψ : ℕ → V) :
    star (g + h) Ψ = star g Ψ + star h Ψ :=
  sorry

/-- Scalar-linearity of the pairing `g ⋆ Ψ` in the polynomial `g`. -/
theorem star_smul (c : R) (g : R[X]) (Ψ : ℕ → V) :
    star (c • g) Ψ = c • star g Ψ :=
  sorry

/-- Additivity of `starCore` in the sequence `Ψ`, applied termwise. -/
theorem starCore_add_sequence (l : ℕ →₀ R) (Ψ Φ : ℕ → V) :
    starCore R (V := V) (fun i ↦ Ψ i + Φ i) (l : ℕ →₀ R) =
      starCore R Ψ l + starCore R Φ l :=
  sorry

/-- Scalar-linearity of `starCore` in the sequence `Ψ`, applied termwise. -/
theorem starCore_smul_sequence (c : R) (l : ℕ →₀ R) (Ψ : ℕ → V) :
    starCore R (fun i ↦ c • Ψ i) l = c • starCore R Ψ l :=
  sorry

/-- The pairing vanishes on the zero sequence. -/
theorem starCore_zero_sequence (l : ℕ →₀ R) :
    starCore R (V := V) (fun _ : ℕ ↦ 0) l = 0 :=
  sorry

/-- Additivity of the pairing `g ⋆ Ψ` in the sequence `Ψ`, applied termwise. -/
theorem star_add_sequence (g : R[X]) (Ψ Φ : ℕ → V) :
    star g (fun i ↦ Ψ i + Φ i) = star g Ψ + star g Φ :=
  sorry

/-- Scalar-linearity of the pairing `g ⋆ Ψ` in the sequence `Ψ`, applied termwise. -/
theorem star_smul_sequence (c : R) (g : R[X]) (Ψ : ℕ → V) :
    star g (fun i ↦ c • Ψ i) = c • star g Ψ :=
  sorry

/-- The pairing `g ⋆ Ψ` vanishes on the zero sequence. -/
theorem star_zero_sequence (g : R[X]) :
    star g (fun _ : ℕ ↦ (0 : V)) = 0 :=
  sorry

/-- The zero polynomial pairs to zero with every sequence, matching the source remark that the
zero polynomial is (technically) a generating polynomial. -/
theorem star_zero (Ψ : ℕ → V) : star (0 : R[X]) Ψ = 0 :=
  sorry

/-- Source monomial formula: the pairing of `c X^j` with `Ψ` is `c • Ψ j`. -/
theorem star_C_mul_X_pow (j : ℕ) (c : R) (Ψ : ℕ → V) :
    star (Polynomial.C c * Polynomial.X ^ j) Ψ = c • Ψ j :=
  sorry

/-- Support-restriction form of the pairing: only coefficients whose index lies in the support
of `g` contribute. -/
theorem starCore_of_support (l : ℕ →₀ R) (Ψ : ℕ → V) :
    starCore R Ψ l = ∑ j ∈ l.support, l j • Ψ j :=
  sorry

/-- Degree correction: since `g.coeff j = 0` for `j > natDegree g`, the pairing only sums over
indices `≤ natDegree g`. This justifies the source's truncation at `k = deg g`. -/
theorem star_correctional_of_natDegree (g : R[X]) (Ψ : ℕ → V) :
    star g Ψ = starCore R Ψ (g.toFinsupp.coeff.filter fun j ↦ j ≤ g.natDegree) :=
  sorry


end GeneratingPolynomial

namespace GeneratingPolynomial

/-- The source notation `g ⋆ Ψ` of Notation 18.1.1 for the polynomial `g : R[X]` acting on the
sequence `Ψ : ℕ → V`. -/
scoped infix:70 " ⋆ " => GeneratingPolynomial.star

end GeneratingPolynomial

end
