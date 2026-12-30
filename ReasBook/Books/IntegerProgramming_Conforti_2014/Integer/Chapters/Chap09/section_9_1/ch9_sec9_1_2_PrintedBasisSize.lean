/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedContract

namespace FlatnessBits.PrintedBasisSize
open Conforti96 RationalSweep RationalAdjacent PrintedHistory PrintedTermination
open RestoreSize (matrixSize)
open Stream (data)
open Polynomial
attribute [local irreducible] matrixAt
variable {n : ℕ} (B : RationalBasis n)

theorem potential (U : Change n) (hu : IsUnit U.det) (t : ℕ) :
    phi B (atRound B U t) ≤ phi B U := by
  induction t generalizing U with
  | zero => exact le_rfl
  | succ t ih =>
    rw [atRound]
    split
    · exact le_rfl
    · rename_i i hi
      obtain ⟨hv,hp⟩ := (PrintedRun.step B U hu i hi).progress
      apply (ih _ hv).trans
      omega

theorem tested_bound (t : ℕ) : phi B (matrixAt B t) ≤ phi B 1 := by
  cases t with
  | zero => rw [matrixAt]
  | succ t =>
    have hu := unit B 1 (by simp) t
    obtain ⟨hv,he,_⟩ := complete B _ hu
    have h := potential B 1 (by simp) t
    rw [invariant B _ _ hu hv he] at h
    rw [matrixAt]
    exact h

theorem matrices : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : RationalBasis d) (t : ℕ),
    matrixSize (matrixAt M t) ≤ p.eval M.encodingSize := by
  obtain ⟨p,hp⟩ := PrintedLength.polynomial
  refine ⟨p + 2 * X * X,?_⟩
  intro d M t
  rw [eval_add,eval_mul,eval_mul,eval_X,eval_ofNat]
  cases t with
  | zero =>
    rw [matrixAt]
    exact (PrintedUniform.identity M).trans (Nat.le_add_left _ _)
  | succ t =>
    exact (hp M _ (valid M _) (tested_bound M _) (sized M _ (Nat.succ_pos t))).trans
      (Nat.le_add_right _ _)

theorem column_size (V : Change n) (hv : IsUnit V.det) :
    (BasisCheck.result B V hv).encodingSize =
      ∑ j, EncodingSize.rationalVector (RationalOrthogonal.columns B V j) := by
  simp only [RationalBasis.encodingSize, rational_matrix_encoding_size,
    EncodingSize.rationalVector_eq_sum, BasisCheck.result, Columns.change,
    RationalOrthogonal.columns, Matrix.col_apply]
  rw [Finset.sum_comm]

theorem all_tapes : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : RationalBasis d) (t : ℕ),
    let V := matrixAt M t
    matrixSize V + WordBasisColumns.cost M V +
      (data (Columns.change M.basisMatrix V)).length ≤ p.eval M.encodingSize := by
  obtain ⟨p,hp⟩ := matrices
  let r := WordBasisColumns.envelope.comp (X + p)
  refine ⟨p + r + (14 * r + 5),?_⟩
  intro d M t
  let V := matrixAt M t
  have hm := hp M t
  have hc : WordBasisColumns.cost M V + (BasisCheck.result M V (valid M t)).encodingSize ≤
      r.eval M.encodingSize := by
    unfold r
    rw [column_size,eval_comp,eval_add,eval_X]
    exact (WordBasisColumns.bound M V).trans (evalMono _ (Nat.add_le_add_left hm _))
  have hw := Conforti96.Small.charge_bound (BasisCheck.result M V (valid M t))
  unfold Conforti96.Small.charge at hw
  change 1 + (data (Columns.change M.basisMatrix V)).length +
    (data (Columns.change M.basisMatrix V)).length ≤ _ at hw
  simp only [eval_add,eval_mul,eval_ofNat]
  change matrixSize V ≤ _ at hm
  dsimp only [V] at *
  omega

end FlatnessBits.PrintedBasisSize
