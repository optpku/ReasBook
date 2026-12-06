/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_5_Polynomial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_4_1
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Example 19.4.1: the conjugate product is fixed by the coefficient-wise Frobenius

For a finite extension `E/F` of finite fields, let `σ` be the `q`-power Frobenius
automorphism of `E` over `F`, `α : E`, and `k = (minpoly F α).natDegree` the period of `α`.
Extending `σ` coefficient-wise to `E[X]`, the conjugate product
`φ = ∏_{i = 0}^{k - 1} (X - σ^i α)` satisfies `σ φ = φ`: the index shift `i ↦ i + 1`
permutes the factors because `σ^[k] α = α`. Consequently each coefficient `c_i` of `φ`
satisfies `σ c_i = c_i`, hence lies in `F`, so `φ ∈ F[X]`.

The polynomial `φ` is the existing `Ch19.Remark_19_4_5.frobeniusConjugatePolynomial`, taken at
`k = (minpoly F α).natDegree`; `k` is the minimal period by Theorem 19.4.1. The
coefficient-wise action of `σ` is the polynomial group-ring action `σ • c`.
-/

public section

universe u v

open Polynomial Ch19.Remark_19_4_5

namespace Ch19.Example_19_4_1

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]
  [Algebra.IsAlgebraic F E] [Finite E]

/-- The source polynomial `φ = ∏_{i = 0}^{k - 1} (X - σ^i α)` at `k = (minpoly F α).natDegree`,
where `σ` is the `q`-power Frobenius automorphism of the finite extension `E/F`. -/
noncomputable abbrev conjugatePolynomial (F : Type u) [Field F] [Fintype F] (E : Type v)
    [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] [Finite E] (α : E) : E[X] :=
  frobeniusConjugatePolynomial E (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E)) α
    (minpoly F α).natDegree

/-- `conjugatePolynomial` is the product of the linear factors `X - σ^i α`, `i < k`. -/
theorem conjugatePolynomial_def (α : E) :
    conjugatePolynomial F E α = ∏ i : Fin (minpoly F α).natDegree,
      (X - C ((⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[i] α)) := frobeniusConjugatePolynomial_def _ _ _ _

/-- Example 19.4.1 (1). With `σ` the `q`-power Frobenius automorphism of the finite extension
`E/F` and `k = (minpoly F α).natDegree`, the coefficient-wise extension of `σ` to `E[X]` fixes
`φ = ∏_{i = 0}^{k - 1} (X - σ^i α)`: `σ(φ) = φ`. -/
theorem smul_frobeniusConjugatePolynomial (α : E) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic F E : Gal(E/F)) •
        conjugatePolynomial F E α = conjugatePolynomial F E α :=
  by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let k := (minpoly F α).natDegree
  let factor (i : ℕ) : E[X] := X - C ((⇑σ)^[i] α)
  have hperiod := Ch19.Theorem_19_4_1.minpoly_natDegree_eq_minimalPeriod (F := F) α
  have period : (⇑σ)^[k] α = α := hperiod.2.2.1
  have closes : factor k = factor 0 := by simp [factor, period]
  have shift (i : ℕ) : σ • factor i = factor (i + 1) := by
    simp only [factor, smul_sub, smul_X, smul_C, Function.iterate_succ_apply']
    rfl
  rw [conjugatePolynomial_def]
  change σ • (∏ i : Fin k, factor i.val) = ∏ i : Fin k, factor i.val
  rw [Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i ∈ Finset.range k, σ • factor i :=
      map_prod (MulSemiringAction.toRingHom _ _ σ) _ _
    _ = ∏ i ∈ Finset.range k, factor (i + 1) :=
      Finset.prod_congr rfl fun i _ => shift i
    _ = _ := by
      have hk : 0 < k := hperiod.2.1
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hn] at closes ⊢
      rw [Finset.prod_range_succ, Finset.prod_range_succ' factor, closes]

/-- Example 19.4.1 (2). Writing `φ = ∑_i c_i X^i`, every coefficient `c_i` of the conjugate
product `φ = ∏_{i = 0}^{k - 1} (X - σ^i α)` is fixed by the coefficient-wise Frobenius `σ`. -/
theorem coeff_smul_eq_self (α : E) (n : ℕ) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic F E : Gal(E/F)) •
        (conjugatePolynomial F E α).coeff n =
      (conjugatePolynomial F E α).coeff n := by
  simpa only [Polynomial.coeff_smul] using
    congrArg (fun p : E[X] => p.coeff n) (smul_frobeniusConjugatePolynomial (F := F) α)

/-- Example 19.4.1 (3). Since the coefficients of `φ = ∏_{i = 0}^{k - 1} (X - σ^i α)` are
fixed by the Frobenius, each of them lies in `F`: it is the image of an element of `F` under
`algebraMap F E`. -/
theorem coeff_mem_range_algebraMap (α : E) (n : ℕ) :
    (conjugatePolynomial F E α).coeff n ∈ Set.range (algebraMap F E) := by
  exact (Ch19.Theorem_19_2_4.frobenius_fixed_iff_mem_range _).mp (coeff_smul_eq_self α n)

/-- Example 19.4.1 (4). Hence `φ` lies in `F[X]`: `φ = ∏_{i = 0}^{k - 1} (X - σ^i α)` is in
the range of `Polynomial.map (algebraMap F E)`. -/
theorem mem_range_map_algebraMap (α : E) :
    conjugatePolynomial F E α ∈
      (Polynomial.mapRingHom (algebraMap F E)).range := by
  exact (Polynomial.mem_map_range _).mpr (coeff_mem_range_algebraMap α)

end Ch19.Example_19_4_1

end
