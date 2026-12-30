/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedTermination

namespace FlatnessBits.PrintedContract
open Conforti96 PrintedHistory PrintedTermination BasisConditions Polynomial Columns
open Stream (data)
attribute [local irreducible] PrintedBasisCode.routine BasisCheck.routine matrixAt index basisAt
variable {n : ℕ} (B : RationalBasis n)

theorem history :
    basisAt B 0 = B.basis ∧
    (∀ t, (EuclideanSpace.equiv (Fin n) ℝ).symm ''
      matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
      Submodule.span ℤ (Set.range (basisAt B t))) ∧
    (∀ t, 0 < t → basis_reduction_condition_i (basisAt B t)) ∧
    (∀ t, 0 < t → (Stable (basisAt B t) ↔ index B ≤ t)) ∧
    (∀ t, index B ≤ t → basisAt B t = basisAt B (index B)) ∧
    FlatnessTransference.PrintedReduced (basisAt B (index B)) :=
  ⟨starts B, preserves B, sized B, stable_iff B, fun _ => constant_after B,
    PrintedTermination.reduced B⟩

def tape := data (change B.basisMatrix (matrixAt B (index B)))

/-- The polynomial for the number of rounds is common to all dimensions.
The bit program and its time polynomial still depend on the dimension. -/
theorem measured : ∃ p a : Polynomial ℕ, ∀ d : ℕ, ∃ q : Polynomial ℕ,
    ∀ M : RationalBasis d,
    0 < index M ∧ index M ≤ a.eval M.encodingSize ∧
    FlatnessTransference.PrintedReduced (basisAt M (index M)) ∧
    ∃ (b : Bool) (t u : ℕ),
      IndexedCode.compute (PrintedBasisCode.routine d p) (data M.basisMatrix) =
        some (tape M, t) ∧
      IndexedCode.compute (BasisCheck.routine d) (tape M) = some ([b], u) ∧
      (∀ j, 0 < j → (LegacyReduction.Reduced (basisAt M j) ↔ index M ≤ j ∧ b = true)) ∧
      (tape M).length < t ∧ 1 < u ∧ t + u ≤ q.eval M.encodingSize ∧
      (∀ k, IndexedCode.evalCode (PrintedBasisCode.routine d p).code (data M.basisMatrix) k =
        if t ≤ k then some (tape M, t) else none) ∧
      (∀ k, IndexedCode.evalCode (BasisCheck.routine d).code (tape M) k =
        if u ≤ k then some ([b], u) else none) := by
  obtain ⟨a,ha⟩ := iterations
  obtain ⟨p,hp⟩ := BasisAudit.measured
  refine ⟨p,a,?_⟩
  intro d
  obtain ⟨q,hq⟩ := hp d
  refine ⟨q,?_⟩
  intro M
  obtain ⟨V,s,t,u,hv,he,_,ht,hu,_,_,hl,hm,hb⟩ := hq M
  have heq := output M he le_rfl
  subst V
  refine ⟨positive M,ha M,PrintedTermination.reduced M,_,t,u,ht,hu,stronger_iff M,hl,hm,hb,?_,?_⟩
  · intro k
    rw [IndexedCode.compute,IndexedCode.exact_run] at ht
    rw [IndexedCode.exact_run]
    exact ChapterNineCost.single ht k
  · intro k
    rw [IndexedCode.compute,IndexedCode.exact_run] at hu
    rw [IndexedCode.exact_run]
    exact ChapterNineCost.single hu k

theorem rejected (h : PrintedRun.run B = some (1, 0)) (hbad : ¬ LegacyReduction.Reduced B.basis)
    (t : ℕ) : ¬ LegacyReduction.Reduced (basisAt B t) := by
  cases t with
  | zero => rwa [starts]
  | succ t =>
    have he := output B h (show index B ≤ t + 1 by rw [index_eq B h]; omega)
    have aux (V : Change n) (hv : IsUnit V.det) (eq : V = 1) :
        B.basisAfterUnimodular V hv = B.basis := by
      subst V
      exact ConditionGap.unit_change B _
    rw [basisAt, aux _ _ he]
    exact hbad

/-- Changing only the recorded stopping time cannot make the printed
execution satisfy the repository's strict terminal specification. -/
theorem no_reindexing :
    ∃ M : RationalBasis 2, (∀ j, ¬ LegacyReduction.Reduced (basisAt M j)) ∧
      ∀ (A : LegacyReduction.Algorithm 2) (j : ℕ),
        A.basisAt M (A.terminationIndex M) ≠ basisAt M j := by
  let M := ConditionGap.diagonal 10 9 (by norm_num) (by norm_num)
  have hh := rejected M ConditionGap.concrete.1 ConditionGap.concrete.2.2.1
  refine ⟨M,hh,?_⟩
  intro A j e
  exact hh j (e ▸ A.strict_reduced M)

end FlatnessBits.PrintedContract
