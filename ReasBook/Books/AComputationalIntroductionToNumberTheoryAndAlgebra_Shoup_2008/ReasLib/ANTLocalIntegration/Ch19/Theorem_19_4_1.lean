/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Proposition_19_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Theorem_19_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Definition_19_4_2_Conjugates
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.ConjRootClass
public import Mathlib.Algebra.Polynomial.BigOperators
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_2_Conjugates
import Mathlib.Algebra.Polynomial.Roots

/-!
# Theorem 19.4.1: conjugates and the minimal polynomial

Let `F` be a finite field and `E/F` an algebraic extension, with `σ` the `q`-power
Frobenius automorphism `FiniteField.frobeniusAlgEquivOfAlgebraic F E` over `F`, `q = #F`.
For `α : E` with minimal polynomial `φ = minpoly F α`, let `k = (minpoly F α).natDegree` be
the degree of `α` over `F`.

The source asserts three facts, stated here atomically: (1) `k` is the least positive
integer with `σ^k α = α`; (2) the distinct conjugates of `α` are exactly
`α, σ α, …, σ^(k-1) α`; (3) `φ` factors over `E` as `φ = ∏ i : Fin k, (X - σ^i α)`.
The product equality is stated after applying `Polynomial.map (algebraMap F E)`, that is,
inside `E[X]`.
-/

public section

universe u v

open Ch19.Remark_19_4_2 Polynomial

namespace Ch19.Theorem_19_4_1

variable {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Algebra F E]
  [Algebra.IsAlgebraic F E] [Finite E]

/-- Theorem 19.4.1 (1). Let `φ = minpoly F α` and let `σ` be the `q`-power Frobenius of `E`
over `F`. The degree `k = φ.natDegree` of `α` over `F` is the smallest positive integer
with `σ^k α = α`, recorded as `k` being positive, fixing `α`, and being the minimal period. -/
theorem minpoly_natDegree_eq_minimalPeriod (α : E) :
    (minpoly F α).natDegree =
        Function.minimalPeriod ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α ∧
      0 < (minpoly F α).natDegree ∧
      (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[(minpoly F α).natDegree] α = α ∧
      ∀ n : ℕ,
        (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[n] α = α ↔
          (minpoly F α).natDegree ∣ n :=
  by
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    let S := IntermediateField.adjoin F ({α} : Set E)
    have ha : IsIntegral F α := Algebra.IsIntegral.isIntegral α
    letI : Algebra.IsAlgebraic F S := IntermediateField.isAlgebraic_adjoin_simple ha
    let f := FiniteField.frobeniusAlgEquivOfAlgebraic F S
    let a : S := IntermediateField.AdjoinSimple.gen F α
    have of_order : orderOf f = (minpoly F α).natDegree :=
      (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F S).trans (IntermediateField.adjoin.finrank ha)
    have hpowers (n : ℕ) : (σ : E → E)^[n] α = α ↔ f^n = 1 := by
      have val_pow : ((f^n) a : E) = (σ : E → E)^[n] α := by
        change S.subtype ((f^n) a) = _
        rw [congrFun (AlgEquiv.coe_pow f n) a,
          FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
          FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow]
        rfl
      constructor
      · intro hn
        have eqHom : (f^n).toAlgHom = (1 : S ≃ₐ[F] S).toAlgHom := by
          apply (IntermediateField.adjoin.powerBasis ha).algHom_ext
          rw [IntermediateField.adjoin.powerBasis_gen]
          exact Subtype.ext (val_pow.trans hn)
        ext x
        exact congrArg Subtype.val (DFunLike.congr_fun eqHom x)
      · intro h
        rw [← val_pow, h]
        rfl
    have ret (n : ℕ) : (σ : E → E)^[n] α = α ↔ (minpoly F α).natDegree ∣ n := by
      rw [hpowers, ← orderOf_dvd_iff_pow_eq_one, of_order]
    have eq : (minpoly F α).natDegree = Function.minimalPeriod (σ : E → E) α := by
      apply Nat.dvd_antisymm
      · exact (ret _).mp (Function.isPeriodicPt_minimalPeriod _ _)
      · exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((ret _).mpr dvd_rfl)
    exact ⟨eq, minpoly.natDegree_pos ha, (ret _).mpr dvd_rfl, ret⟩

/-- The return exponents of `α : E` under the `q`-power Frobenius `σ` are exactly the
multiples of the degree `k = (minpoly F α).natDegree` of `α` over `F`. -/
theorem minpoly_natDegree_dvd_of_frobenius_iterate_eq_self (α : E) {n : ℕ}
    (h : (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[n] α = α) :
    (minpoly F α).natDegree ∣ n :=
  (minpoly_natDegree_eq_minimalPeriod α).2.2.2 n |>.mp h

/-- The degree of `α : E` over `F` enumerates the same `σ`-orbit as its minimal period,
since it is the minimal period of `α` under `σ`. -/
theorem range_minpoly_natDegree_eq_range_minimalPeriod [DecidableEq E] (α : E) :
    (Finset.range (minpoly F α).natDegree).image
        (fun i : ℕ ↦ (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[i] α) =
      (Finset.range (Function.minimalPeriod
          ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α)).image
        (fun i : ℕ ↦ (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[i] α) :=
  by rw [(minpoly_natDegree_eq_minimalPeriod α).1]

/-- Theorem 19.4.1 (2). The conjugacy class of `α : E` under the `q`-power Frobenius `σ`,
namely the set of all `σ`-iterates of `α`, is the finite set of the
`k = (minpoly F α).natDegree` distinct elements `α, σ α, …, σ^(k-1) α`. Decidable
equality of `E` is only needed to form the finite orbit as a `Finset`. -/
theorem conjugacyClass_eq_range_natDegree_minpoly [DecidableEq E] (α : E) :
    conjugacyClass ⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E) α =
      ((Finset.range (minpoly F α).natDegree).image
        fun i : ℕ ↦ (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[i] α : Finset E) :=
  by
    ext β
    rw [mem_conjugacyClass_iff, isConjugate_iff_exists_iterate]
    rcases minpoly_natDegree_eq_minimalPeriod (F := F) α with ⟨hperiod, hpos, _, _⟩
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n % (minpoly F α).natDegree, Nat.mod_lt n hpos, ?_⟩
      rw [hperiod, Function.iterate_mod_minimalPeriod_eq, ← hn]
    · rintro ⟨i, _, hi⟩
      exact ⟨i,hi.symm⟩

/-- The `k = (minpoly F α).natDegree` iterates `α, σ α, …, σ^(k-1) α` of `α : E` under the
`q`-power Frobenius `σ` are pairwise distinct, so the conjugacy class of `α` has exactly
`k` elements. -/
theorem frobenius_iterate_injOn_range_natDegree_minpoly (α : E) :
    Set.InjOn (fun n : ℕ ↦ (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[n] α)
      (Finset.range (minpoly F α).natDegree : Set ℕ) :=
  by
    intro a ha b hb h
    apply Function.iterate_injOn_Iio_minimalPeriod ?_ ?_ h
    · simpa [(minpoly_natDegree_eq_minimalPeriod α).1] using ha
    · simpa [(minpoly_natDegree_eq_minimalPeriod α).1] using hb

/-- Theorem 19.4.1 (3). The minimal polynomial `φ = minpoly F α` of `α : E` factors over the
extension field `E` as `φ = ∏ i : Fin k, (X - σ^i α)`, where `k = φ.natDegree` is the degree
of `α` over `F` and `σ` is the `q`-power Frobenius of `E` over `F`. The statement is the
image of the factorization under `Polynomial.map (algebraMap F E)`, i.e. it lives in `E[X]`. -/
theorem map_minpoly_eq_prod_frobenius_iterate (α : E) :
    Polynomial.map (algebraMap F E) (minpoly F α) =
      ∏ i : Fin (minpoly F α).natDegree,
        (X - C ((⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[i.1] α)) :=
  by
    classical
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
    let R := fun i : Fin (minpoly F α).natDegree => (σ : E → E)^[i.val] α
    let p := Polynomial.map (algebraMap F E) (minpoly F α)
    have hr : Function.Injective R := by
      intro x y h
      apply Fin.ext
      exact frobenius_iterate_injOn_range_natDegree_minpoly α
        (Finset.mem_range.mpr x.isLt) (Finset.mem_range.mpr y.isLt) h
    let vals := Finset.univ.image R
    have mp : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral α)).map (algebraMap F E)
    have hroot (i : Fin (minpoly F α).natDegree) : R i ∈ p.roots := by
      apply (Polynomial.mem_roots mp.ne_zero).mpr
      change p.eval (R i) = 0
      rw [show R i = (σ^i.val) α from congrFun (AlgEquiv.coe_pow σ i.val).symm α,
        Polynomial.eval_map_algebraMap]
      exact minpoly.aeval_algHom F (σ^i.val).toAlgHom α
    have hle : vals.val ≤ p.roots :=
      Finset.val_le_iff_val_subset.mpr (fun x hx => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
        exact hroot i)
    let prod := (vals.val.map fun x => (X - C x : E[X])).prod
    have div : prod ∣ p := (Multiset.prod_X_sub_C_dvd_iff_le_roots mp.ne_zero vals.val).mpr hle
    have mon : prod.Monic := monic_multisetProd_X_sub_C vals.val
    have hcard : vals.card = (minpoly F α).natDegree := by
      simp [vals, Finset.card_image_of_injective _ hr]
    have deg : p.natDegree ≤ prod.natDegree := by
      rw [show prod.natDegree = vals.card from natDegree_multiset_prod_X_sub_C_eq_card vals.val,
        hcard, show p.natDegree = (minpoly F α).natDegree from Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective _]
    change p = ∏ i, (X - C (R i))
    rw [eq_of_monic_of_dvd_of_natDegree_le mon mp div deg]
    change (∏ x ∈ vals, (X - C x)) = _
    exact Finset.prod_image (fun _ _ _ _ eq => hr eq)

/-- Every Frobenius conjugate `σ^i α` of `α : E` lies in the simple extension `F⟮α⟯`, so
each linear factor `X - σ^i α` in the factorization of `minpoly F α` has coefficients in
`F⟮α⟯`, as the source emphasizes. -/
theorem frobenius_iterate_mem_adjoin (α : E) (i : ℕ) :
    (⇑(FiniteField.frobeniusAlgEquivOfAlgebraic F E))^[i] α ∈
      IntermediateField.adjoin F {α} :=
  by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
    change α ^ (Fintype.card F ^ i) ∈ IntermediateField.adjoin F {α}
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F α) _

end Ch19.Theorem_19_4_1

end
