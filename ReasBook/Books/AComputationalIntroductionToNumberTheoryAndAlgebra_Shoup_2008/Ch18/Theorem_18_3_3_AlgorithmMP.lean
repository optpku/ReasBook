/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_2
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Prod

/-!
# Algorithm MP: minimal polynomials of a full-rank linearly generated sequence (Shoup, §18.3)

Reusable foundation for Shoup §18.3 "Computing minimal polynomials: a more general case". The
source fixes a sequence `Ψ = {αᵢ} : ℕ → V` in an `F`-vector space `V` of finite dimension
`ℓ > 0` and studies the minimal polynomial `φ ∈ F[X]` of `Ψ` (the monic generator of the ideal
`G(Ψ)` of generating polynomials, `Definition 18.1.2`), together with Algorithm MP which recovers
`φ` from the first `2M` terms of `Ψ`, where `M > 0` bounds `m := deg(φ)`.

The reusable owners formalized here:

* `sequenceShift`, the source's shift `(σ Ψ) i = Ψ (i+1)`, the concrete `F`-linear operator on
  sequences realizing the substitution `X ↦ σ` of `Definition 18.1.2`;
* `IsGeneratingPolynomial Ψ g := g ∈ G(Ψ)`, the source condition (18.1) specialized to the
  concrete shift (a thin bridge to `GeneratingPolynomial.IsGeneratingPolynomial sequenceShift`);
* `IsMinimalPolynomial Ψ φ`, the source's "monic polynomial of least degree" generating `Ψ`
  (equivalently the monic generator of `G(Ψ)`);
* `FullRank Ψ m`, the source's *full-rank* hypothesis: the first `m` terms `{αᵢ}ᵢ₌₀^{m-1}` form a
  linearly independent family;
* the correctness kernel `eq_of_monic_dvd_of_isGenerating`, which is the source's justification
  that Algorithm MP outputs `φ`: a monic divisor `g` of `φ` that is a generating polynomial for
  `Ψ` must equal `φ`;
* the cost carrier `AlgorithmMPCost` recording the `O(M ℓ)` expected-operation-count certificate
  together with the input parameters `M` and `ℓ`.

The source text is Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.3;
the labeled source entry for this material is `Ch18/Theorem_18_3_3.lean`.
-/

public section

open Polynomial Filter Asymptotics

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- The shift operator `σ` on sequences `ℕ → V`, `(σ Ψ) i = Ψ (i+1)`, the concrete `F`-linear
map realizing the substitution `X ↦ σ` used in `Definition 18.1.2`. Its iterates give the shifted
pairings `(Xⁱ g) ⋆ Ψ = (aeval σ (Xⁱ * g)) • Ψ` of source condition (18.1). -/
noncomputable def sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V) where
  toFun Ψ := fun i => Ψ (i + 1)
  map_add' Ψ Φ := by ext i; simp
  map_smul' c Ψ := by ext i; simp

/-- The source condition (18.1) for the specified sequence. -/
def IsGeneratingPolynomialOfSequence (Ψ : ℕ → V) (g : F[X]) : Prop :=
  ANTLocal.Ch18.generates g Ψ

theorem isGeneratingPolynomialOfSequence_iff (Ψ : ℕ → V) (g : F[X]) :
    IsGeneratingPolynomialOfSequence Ψ g ↔
      g ∈ ANTLocal.Ch18.vectorAnnihilator (sequenceShift (F := F)) Ψ := by sorry

theorem isGeneratingPolynomialOfSequence_iff_isGeneratingPolynomial (Ψ : ℕ → V) (g : F[X]) :
    IsGeneratingPolynomialOfSequence Ψ g ↔
      GeneratingPolynomial.IsGeneratingPolynomial (sequenceShift (F := F)) Ψ g := by sorry

/-- The minimal polynomial `φ` of the sequence `Ψ`: the monic generating polynomial of least
degree, i.e. the source's "monic polynomial `φ ∈ F[X]` of least degree" generating `Ψ`. The
source's `m := deg(φ)` is then `φ.natDegree`. -/
noncomputable def IsMinimalPolynomial (Ψ : ℕ → V) (φ : F[X]) : Prop :=
  φ.Monic ∧ IsGeneratingPolynomialOfSequence Ψ φ ∧
    ∀ g : F[X], IsGeneratingPolynomialOfSequence Ψ g → g ≠ 0 → φ.degree ≤ g.degree

/-- Unfolding companion for `IsMinimalPolynomial`: `φ` is the minimal polynomial of `Ψ` exactly
when it is monic, a generating polynomial for `Ψ`, and of least degree among the non-zero
generating polynomials. -/
theorem isMinimalPolynomial_iff (Ψ : ℕ → V) (φ : F[X]) :
    IsMinimalPolynomial Ψ φ ↔
      φ.Monic ∧ IsGeneratingPolynomialOfSequence Ψ φ ∧
        ∀ g : F[X], IsGeneratingPolynomialOfSequence Ψ g → g ≠ 0 → φ.degree ≤ g.degree :=
  sorry

/-- Monicity projection of `IsMinimalPolynomial`: the minimal polynomial of `Ψ` is monic. -/
theorem IsMinimalPolynomial.monic {Ψ : ℕ → V} {φ : F[X]} (h : IsMinimalPolynomial Ψ φ) :
    φ.Monic :=
  sorry

/-- Generating-projection of `IsMinimalPolynomial`: the minimal polynomial of `Ψ` is a generating
polynomial for `Ψ`. -/
theorem IsMinimalPolynomial.isGenerating {Ψ : ℕ → V} {φ : F[X]} (h : IsMinimalPolynomial Ψ φ) :
    IsGeneratingPolynomialOfSequence Ψ φ :=
  sorry

/-- Divisor companion of `IsMinimalPolynomial`, the source's characterization "`g ∈ G(Ψ)` if and
only if `φ` divides `g`": every generating polynomial for `Ψ` is a multiple of the minimal
polynomial `φ`. -/
theorem IsMinimalPolynomial.dvd_of_isGenerating {Ψ : ℕ → V} {φ g : F[X]}
    (h : IsMinimalPolynomial Ψ φ) (hg : IsGeneratingPolynomialOfSequence Ψ g) :
    φ ∣ g :=
  sorry

/-- The source's *full-rank* hypothesis: the first `m` terms `{αᵢ}ᵢ₌₀^{m-1}` of the sequence `Ψ`
form a linearly independent family, i.e. `LinearIndependent F (fun i : Fin m => Ψ i)`. In the
source, `m := deg(φ)` is the degree of the minimal polynomial. -/
def FullRank (F : Type u) [Field F] {V : Type v} [AddCommGroup V] [Module F V]
    (Ψ : ℕ → V) (m : ℕ) : Prop :=
  LinearIndependent F (fun i : Fin m => Ψ i)

/-- Unfolding companion for `FullRank`: the first `m` terms of `Ψ` are linearly independent. -/
theorem fullRank_iff (Ψ : ℕ → V) (m : ℕ) :
    FullRank F Ψ m ↔ LinearIndependent F (fun i : Fin m => Ψ i) :=
  sorry

/-- Correctness kernel of Algorithm MP (Shoup §18.3). Let `Ψ` be a full-rank sequence with
minimal polynomial `φ`, and let `g` be a monic divisor of `φ` that is a generating polynomial for
`Ψ` (`g ⋆ Ψ = 0`, the exit condition of Algorithm MP's main loop). Then `g = φ`: this is the
source's assertion that when the loop halts, `g` is exactly the minimal polynomial `φ`, so
Algorithm MP correctly computes `φ`. -/
theorem eq_of_monic_dvd_of_isGenerating {Ψ : ℕ → V} {φ g : F[X]}
    (hφ : IsMinimalPolynomial Ψ φ) (hgmonic : g.Monic) (hg : IsGeneratingPolynomialOfSequence Ψ g)
    (hdvd : g ∣ φ) :
    g = φ := by
  obtain ⟨hφmonic, _, hmin⟩ := hφ
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hgmonic hφmonic hdvd
    (Polynomial.natDegree_le_natDegree (hmin g hg hgmonic.ne_zero))).symm

/-- Degree clause of the correctness kernel: the bound `M > 0` on `m = deg(φ)` together with the
full-rank hypothesis forces the degree of the loop value `g` to be at most `M`, `g.natDegree ≤ M`.
This is the source's observation "`g` is a divisor of `φ`; in particular `deg(g) ≤ M`". -/
theorem natDegree_le_of_monic_dvd {Ψ : ℕ → V} {φ g : F[X]} {M : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hg : IsGeneratingPolynomialOfSequence Ψ g) (hdvd : g ∣ φ)
    (hg0 : g ≠ 0) (hM : φ.natDegree ≤ M) :
    g.natDegree ≤ M :=
  sorry

/-- The `O(M ℓ)` cost carrier of Algorithm MP (Shoup §18.3). The source states that given an upper
bound `M > 0` on `m = deg(φ)` and the first `2M` terms of `Ψ`, Algorithm MP uses an *expected*
number of `O(M ℓ)` operations in `F`, where `ℓ = dim_F(V) > 0`. The data are the parameters `M`
and `ℓ` together with the expected operation count as a function of `(M, ℓ)`; the single
`Prop`-field is the source's `O(M ℓ)` certificate `cost =O[atTop ×ˢ atTop] (M, ℓ) ↦ M * ℓ`. -/
structure AlgorithmMPCost where
  /-- The source's `M > 0`: an upper bound on `m = deg(φ)`. -/
  M : ℕ
  /-- The source's `ℓ > 0`: the dimension `dim_F(V)` of the ambient vector space. -/
  ell : ℕ
  /-- The expected number of operations in `F` performed by Algorithm MP, as a function of the
  input parameters `(M, ℓ)`. The source gives no closed form, so it is named data. -/
  expectedOperations : ℕ → ℕ → ℝ
  /-- The source's "an expected number of `O(M ℓ)` operations in `F`", in the joint asymptotic
  variable `(M, ℓ)`: the expected operation count is big-`O` of the product `M * ℓ`. -/
  operations_bigO : (fun p : ℕ × ℕ => expectedOperations p.1 p.2) =O[atTop ×ˢ atTop]
    (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ))

/-- Structure floor of `AlgorithmMPCost`: build the Algorithm MP cost carrier from the bound `M`,
the dimension `ℓ`, the expected-operation-count function, and the source's `O(M ℓ)` certificate.
No instance declaration or registration refers to `AlgorithmMPCost`; it is passed explicitly. -/
def mkAlgorithmMPCost (M ell : ℕ) (cost : ℕ → ℕ → ℝ)
    (hcost : (fun p : ℕ × ℕ => cost p.1 p.2) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ))) :
    AlgorithmMPCost where
  M := M
  ell := ell
  expectedOperations := cost
  operations_bigO := hcost

/-- Unfolding companion for the structure floor: the bound `M` of
`mkAlgorithmMPCost M ell cost hcost` is the supplied `M`. -/
theorem mkAlgorithmMPCost_M (M ell : ℕ) (cost : ℕ → ℕ → ℝ)
    (hcost : (fun p : ℕ × ℕ => cost p.1 p.2) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ))) :
    (mkAlgorithmMPCost M ell cost hcost).M = M :=
  sorry

/-- Unfolding companion for the structure floor: the dimension `ℓ` of
`mkAlgorithmMPCost M ell cost hcost` is the supplied `ell`. -/
theorem mkAlgorithmMPCost_ell (M ell : ℕ) (cost : ℕ → ℕ → ℝ)
    (hcost : (fun p : ℕ × ℕ => cost p.1 p.2) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ))) :
    (mkAlgorithmMPCost M ell cost hcost).ell = ell :=
  sorry

/-- Clause projection: for any Algorithm MP cost carrier `C`, the expected operation count is
big-`O` of the product `M * ℓ`, the source's `O(M ℓ)` estimate. -/
theorem AlgorithmMPCost.operations_bigO_field (C : AlgorithmMPCost) :
    (fun p : ℕ × ℕ => C.expectedOperations p.1 p.2) =O[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ => (p.1 : ℝ) * (p.2 : ℝ)) :=
  sorry

end GeneratingPolynomial

end
