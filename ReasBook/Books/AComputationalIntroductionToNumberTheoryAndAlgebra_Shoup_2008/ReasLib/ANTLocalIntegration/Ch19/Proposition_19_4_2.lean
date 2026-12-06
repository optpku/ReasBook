/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_5_Polynomial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Proposition_19_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_4_1
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Proposition 19.4.2: the conjugate product is the minimal polynomial of `α`

In the §19.4 setup, `F` is a finite field, `E/F` is a finite algebraic extension, and `σ` is
the `q`-power Frobenius `FiniteField.frobeniusAlgEquivOfAlgebraic F E` over `F`. For `α : E`
the number `k` is its period `Function.minimalPeriod ⇑σ α` under `σ`, and
`φ = frobeniusConjugatePolynomial E (⇑σ) α k = ∏ i : Fin k, (X - σ^[i] α)` is the source's
conjugate product, owned by `Ch19.Remark_19_4_5`.

The proposition proves that `φ` is the minimal polynomial of `α`: any `f ∈ F[X]` vanishing at
`α` vanishes at every conjugate `σ^[i] α`, hence is divisible by each factor and (the
conjugates being pairwise distinct) by `φ`; and `Polynomial.map (algebraMap F E) (minpoly F α)
= φ`. Since `deg φ = k`, the number `k` is the degree of `α` over `F`.
-/

public section

universe u v

open Polynomial Ch19.Remark_19_4_5

namespace Ch19.Proposition_19_4_2

open Ch19.Theorem_19_4_1

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]
  [Algebra.IsAlgebraic F E] [Finite E]

/-- The `q`-power Frobenius automorphism `σ` of `E` over the finite field `F`. -/
noncomputable abbrev qFrobenius (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] : E ≃ₐ[F] E :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F E

/-- The period `k` of `α : E` under the `q`-power Frobenius `σ` of `E` over `F`. -/
noncomputable def frobeniusPeriod (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] (α : E) : ℕ :=
  Function.minimalPeriod (⇑(qFrobenius F E)) α

/-- The conjugate product `φ = ∏ i : Fin k, (X - σ^[i] α)` for the `q`-power Frobenius `σ`
and the period `k = frobeniusPeriod F E α`. -/
noncomputable def conjugateProduct (F : Type u) (E : Type v) [Field F] [Fintype F] [Field E]
    [Algebra F E] [Algebra.IsAlgebraic F E] (α : E) : E[X] :=
  frobeniusConjugatePolynomial E (⇑(qFrobenius F E)) α (frobeniusPeriod F E α)

/-- The period `k` is positive, so `φ` is a genuine product of `k` linear factors. -/
theorem frobeniusPeriod_pos (α : E) : 0 < frobeniusPeriod F E α := by
  have h := minpoly_natDegree_eq_minimalPeriod (F := F) α
  rw [frobeniusPeriod, ← h.1]
  exact h.2.1

/-- `φ` unfolds as the product of the linear factors `X - σ^[i] α` over `i < k`. -/
theorem conjugateProduct_def (α : E) :
    conjugateProduct F E α = ∏ i : Fin (frobeniusPeriod F E α),
      (X - C ((⇑(qFrobenius F E))^[(i : ℕ)] α)) := by
  exact frobeniusConjugatePolynomial_def _ _ _ _

/-- `φ` has degree `k`: it is a product of `k` linear factors. -/
theorem natDegree_conjugateProduct (α : E) :
    (conjugateProduct F E α).natDegree = frobeniusPeriod F E α := by
  rw [conjugateProduct_def, natDegree_finsetProd_X_sub_C_eq_card,
    Finset.card_univ, Fintype.card_fin]

/-- Proposition 19.4.2 (1): for every integer `i`, the Frobenius conjugate `σ^[i] α` is a root
of every `f ∈ F[X]` of which `α` is a root, since `σ^[i] (f α) = f (σ^[i] α)` and
`σ^[i] 0 = 0`. -/
theorem frobeniusConjugate_aeval_eq_zero (α : E) {f : F[X]} (hf : aeval α f = 0) (i : ℕ) :
    aeval ((⇑(qFrobenius F E))^[i] α) f = 0 := by
  let σ := qFrobenius F E
  rw [← congrFun (AlgEquiv.coe_pow σ i),
    aeval_algHom_apply (σ ^ i) α f, hf, map_zero]

/-- Proposition 19.4.2 (2): if `f ∈ F[X]` has `α` as a root, then `φ` divides the image of
`f` in `E[X]`, because all conjugates of `α` are roots of `f` and are pairwise distinct. -/
theorem conjugateProduct_dvd (α : E) {f : F[X]} (hf : aeval α f = 0) :
    conjugateProduct F E α ∣ Polynomial.map (algebraMap F E) f := by
  classical
  let σ := qFrobenius F E
  let R := fun i : Fin (frobeniusPeriod F E α) => (σ : E → E)^[i.val] α
  let p := Polynomial.map (algebraMap F E) f
  have hr : Function.Injective R := by
    intro i j hij
    apply Fin.ext
    exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij
  change conjugateProduct F E α ∣ p
  by_cases hp : p = 0
  · rw [hp]
    exact dvd_zero _
  let vals := Finset.univ.image R
  have belongs (x : E) (hx : x ∈ vals) : x ∈ p.roots := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply (Polynomial.mem_roots hp).mpr
    change (Polynomial.map (algebraMap F E) f).eval (R i) = 0
    rw [Polynomial.eval_map_algebraMap]
    exact frobeniusConjugate_aeval_eq_zero (F := F) α hf i.val
  have roots_le : vals.val ≤ p.roots := by
    exact Multiset.le_iff_subset (Finset.nodup vals) |>.mpr belongs
  have div := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp vals.val).2 roots_le
  have hprod : (∏ x ∈ vals, (X - C x)) = ∏ i, (X - C (R i)) :=
    Finset.prod_image (fun _ _ _ _ eq => hr eq)
  rw [conjugateProduct_def]
  change (∏ i, (X - C (R i))) ∣ p
  rw [← hprod]
  exact div

/-- Proposition 19.4.2 (3): `φ` is the image under `Polynomial.map (algebraMap F E)` of the
minimal polynomial of `α`; in `E[X]` the product `∏ i : Fin k, (X - σ^[i] α)` is the minimal
polynomial of `α` over `F`. -/
theorem map_minpoly_eq_conjugateProduct (α : E) :
    Polynomial.map (algebraMap F E) (minpoly F α) = conjugateProduct F E α := by
  have h : (minpoly F α).natDegree = frobeniusPeriod F E α :=
    (minpoly_natDegree_eq_minimalPeriod (F := F) α).1
  rw [conjugateProduct_def, ← h]
  exact map_minpoly_eq_prod_frobenius_iterate α

/-- Proposition 19.4.2 (4): the number `k` is the degree of `α` over `F`, written as the
natural degree of the minimal polynomial: `deg (minpoly F α) = k`. -/
theorem natDegree_minpoly_eq_frobeniusPeriod (α : E) :
    (minpoly F α).natDegree = frobeniusPeriod F E α := by
  exact (minpoly_natDegree_eq_minimalPeriod (F := F) α).1

/-- Proposition 19.4.2 (5), subfield-degree form: `k` is the degree `[F⟮α⟯ : F]` of the simple
extension generated by `α` over `F`. -/
theorem finrank_adjoin_eq_frobeniusPeriod (α : E) :
    Module.finrank F (IntermediateField.adjoin F ({(α : E)} : Set E)) =
      frobeniusPeriod F E α := by
  exact (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)).trans
    (natDegree_minpoly_eq_frobeniusPeriod α)

end Ch19.Proposition_19_4_2

end
