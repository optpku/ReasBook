/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.Algebra.Polynomial.Splits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_10_2

public section

universe u

open Polynomial

namespace Ch16

/-- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 461.



 -/
theorem exists_finite_extension_factors {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0)
    (n : ℕ) (hn : f.natDegree = n) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E) (c : F),
      ∃ α : Fin n → E, f.map (algebraMap F E) = C (algebraMap F E c) * ∏ i, (X - C (α i)) :=
  by
    let q := f.map (algebraMap F (SplittingField f))
    have hq : q.Splits := SplittingField.splits f
    let l := q.roots.toList
    have hlen : l.length = n := by
      simp only [l, Multiset.length_toList, ← hq.natDegree_eq_card_roots, q, natDegree_map, hn]
    let α : Fin n → SplittingField f := fun i ↦ l[↑i]'(hlen.symm ▸ i.isLt)
    have hp : (∏ i : Fin n, (X - C (α i))) = (q.roots.map (fun x ↦ X - C x)).prod := by
      rw [← Multiset.prod_map_toList, ← Fin.prod_univ_fun_getElem]
      exact Fintype.prod_equiv (finCongr hlen.symm) _ _ fun i ↦ rfl
    refine ⟨SplittingField f, inferInstance, inferInstance, inferInstance, f.leadingCoeff, α, ?_⟩
    rw [hp]
    simpa only [q, leadingCoeff_map_of_injective (algebraMap F (SplittingField f)).injective] using
      hq.eq_prod_roots

/-- A root-indexed family in the splitting field of `f`, obtained by enumerating the multiset
`(f.map (algebraMap F (SplittingField f))).roots` with repeats; when `f.natDegree = n` this
enumerates all `n` roots (see `roots_card_eq`). -/
noncomputable def rootsFamily (F : Type u) [Field F] (f : F[X]) (n : ℕ) :
    Fin n → SplittingField f :=
  fun i ↦ (((f.map (algebraMap F (SplittingField f))).roots.toList.take n).getD
    (i : ℕ) 0)

/-- Companion to the main statement: the root multiset of the image of `f` in its splitting
field has cardinality equal to the degree `n` of `f`. This is the degree-indexed form of the
mathlib fact `Polynomial.Splits.natDegree_eq_card_roots`. -/
theorem roots_card_eq {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0) (n : ℕ)
    (hn : f.natDegree = n) :
    (f.map (algebraMap F (SplittingField f))).roots.card = n := by
      rw [← (SplittingField.splits f).natDegree_eq_card_roots, natDegree_map, hn]

/-- Companion to the main statement: the image of a nonzero `f` in its splitting field factors
as its leading coefficient times the product of `X - α` over the roots `α`. This is the
mathlib bridge `Polynomial.Splits.eq_prod_roots` for the canonical splitting field. -/
theorem factors_splittingField {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0) :
    f.map (algebraMap F (SplittingField f)) =
      C (algebraMap F (SplittingField f) f.leadingCoeff) *
        ((f.map (algebraMap F (SplittingField f))).roots.map
          (fun x ↦ X - C x)).prod := by
            simpa only [leadingCoeff_map_of_injective (algebraMap F (SplittingField f)).injective] using
              (SplittingField.splits f).eq_prod_roots

/-- The canonical concrete witness for the main statement, realized in the splitting field
`SplittingField f` with its canonical `Field`, `Algebra F`, and `FiniteDimensional F`
structures; the scalar is `f.leadingCoeff` and the root family is `rootsFamily F f n`. -/
theorem finite_extension_witness_splittingField {F : Type u} [Field F] {f : F[X]}
    (hf : f ≠ 0) (n : ℕ) (hn : f.natDegree = n) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E) (c : F),
      ∃ α : Fin n → E, f.map (algebraMap F E) = C (algebraMap F E c) * ∏ i, (X - C (α i)) :=
  ⟨SplittingField f, inferInstance, inferInstance, inferInstance, f.leadingCoeff,
    rootsFamily F f n, by
      let q := f.map (algebraMap F (SplittingField f))
      let l := q.roots.toList
      have hlen : l.length = n := by
        simpa only [l, q, Multiset.length_toList] using roots_card_eq hf n hn
      have hp : (∏ i : Fin n, (X - C (rootsFamily F f n i))) =
          (q.roots.map (fun x ↦ X - C x)).prod := by
        rw [← Multiset.prod_map_toList, ← Fin.prod_univ_fun_getElem]
        apply Fintype.prod_equiv (finCongr hlen.symm)
        intro i
        change X - C ((l.take n).getD ↑i 0) = X - C (l[↑i]'(hlen.symm ▸ i.isLt))
        rw [List.take_of_length_le hlen.le]
        have hi : (i : ℕ) < l.length := hlen.symm ▸ i.isLt
        simp only [List.getD_eq_getElem?_getD, getElem?_pos l (i : ℕ) hi, Option.getD_some]
        rfl
      rw [hp]
      exact factors_splittingField hf⟩

end Ch16
