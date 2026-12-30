/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OutputConflict

namespace FlatnessBits.PrintedOutput
open Conforti96 RationalOrthogonal PrintedHistory PrintedTermination
open Binary Stream AxisCost
open scoped Matrix

theorem basis_injective {n : ℕ} : Function.Injective (@RationalBasis.basis n) := by
  intro B D he
  have hh : B.basisMatrix = D.basisMatrix := by
    ext i j
    have h := congrArg (fun b : Frame n => b j i) he
    simp only [RationalBasis.basis, EuclideanBasisOfMatrix.apply_eq_col,
      Matrix.col_apply, Matrix.map_apply, Rat.coe_castHom, Rat.cast_inj] at h
    exact h
  cases B
  cases D
  cases hh
  rfl

/-- The only pair visited in dimension two is (1,0) in zero-based indexing. -/
theorem first_columns (B : RationalBasis 2) :
    basisAt B 1 0 = B.basis 0 ∧
    basisAt B 1 1 = B.basis 1 -
      (round (coeff B 1 1 0) : ℝ) • B.basis 0 := by
  let z := round (coeff B 1 1 0)
  have hu : IsUnit (1 : Change 2).det := by simp
  have h : (0 : Fin 2) ≠ 1 := by decide
  have h0 := B.basisAfterUnimodular_mulTransvection_apply 1 hu h (-z) 0
  rw [if_neg h, ConditionGap.unit_change] at h0
  have h1 := B.basisAfterUnimodular_mulTransvection_apply_same_sub 1 hu h z
  rw [ConditionGap.unit_change] at h1
  exact ⟨h0, h1⟩

theorem typed_first_stop : HonorsFirstStop (fun B D => returned B = D) := by
  intro B
  refine ⟨round (coeff B 1 1 0), ?_, ?_⟩
  · intro k
    have h := nearest B 1 (by simp) 1 0
    rw [ConditionGap.unit_change] at h
    rw [h]
    exact round_le _ _
  · intro D h0 h1 hs
    have hd : basisAt B 1 = D.basis := by
      ext j : 1
      fin_cases j
      · exact (first_columns B).1.trans h0.symm
      · exact (first_columns B).2.trans h1.symm
    rw [← hd] at hs
    have hi := (stable_iff B 1 (by decide)).mp hs
    apply basis_injective
    rw [returned_basis, ← constant_after B hi, hd]

/-- The verified interpreter obeys the first-return rule. Its successful
answers cannot be reinterpreted as terminal outputs of the old API. -/
theorem execution_conflict :
    ∃ (g : BitRoutine) (f : Polynomial ℕ),
      (∀ {n : ℕ} (B : RationalBasis n), ∃ t,
        Trace g (data B.basisMatrix) (data (returned B).basisMatrix) t ∧
        (data B.basisMatrix).length + t + (data (returned B).basisMatrix).length ≤
          f.eval B.encodingSize) ∧
      HonorsFirstStop (EmitsBasis g.code) ∧
      ∀ A : LegacyReduction.Algorithm 2, ∃ B, ∀ D,
        EmitsBasis g.code B D → A.basisAt B (A.terminationIndex B) ≠ D.basis := by
  obtain ⟨g, a, f, h⟩ := textbook
  have he (B : RationalBasis 2) : EmitsBasis g.code B (returned B) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,t,ht,_⟩ := h B
    exact ⟨t,t,by rw [ht.2.2 t, if_pos le_rfl]⟩
  have hf : HonorsFirstStop (EmitsBasis g.code) := by
    intro B
    obtain ⟨z, hm, hz⟩ := typed_first_stop B
    refine ⟨z,hm,?_⟩
    intro D h0 h1 hs
    rw [← hz D h0 h1 hs]
    exact he B
  refine ⟨g,f,?_,hf,?_⟩
  · intro n B
    obtain ⟨_,_,_,_,_,_,_,_,_,t,ht,hb,_⟩ := h B
    exact ⟨t,ht,hb⟩
  · intro A
    by_contra! ha
    exact program_conflict ⟨g.code,A,hf,ha⟩

end FlatnessBits.PrintedOutput
