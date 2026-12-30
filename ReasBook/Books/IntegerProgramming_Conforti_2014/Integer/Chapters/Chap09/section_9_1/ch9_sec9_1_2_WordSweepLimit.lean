/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSweep
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordTableLimit
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.AnswerSize

/-! Arithmetic cost and output length for one sweep in fixed dimension.
Every column uses the matrix returned by its predecessor. The bound is
for the word operations counted by WordSweep, excluding host control. -/
namespace FlatnessBits.WordSweepLimit
open Conforti96 RationalOrthogonal Polynomial RestoreSize WordSweep

theorem shear_bound (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis n) (U : Change n)
    (j k : Fin n), shearCost B U j k + matrixSize (RationalSweep.shear B U j k) ≤
      p.eval (B.encodingSize + matrixSize U) := by
  obtain ⟨p,hp⟩ := WordTableLimit.certified n
  obtain ⟨q,hq⟩ := WordVectorLimit.projection
  obtain ⟨r,hr⟩ := ClosestInteger.certified
  let a := WordBasisColumns.envelope
  let b := p.comp a
  let c := q.comp (a+b)
  refine ⟨a + b + c + r.comp c + WordShear.envelope.comp (X+c),?_⟩
  intro B U j k
  let s := B.encodingSize + matrixSize U
  have ha : WordBasisColumns.cost B U + WordTableLimit.size (columns B U) ≤ a.eval s :=
    WordBasisColumns.bound B U
  have hb : WordOrthogonalTable.cost (columns B U) n + WordTableLimit.size (orth B U) ≤
      b.eval s := by
    rw [show b.eval s = p.eval (a.eval s) from eval_comp]
    exact (hp _).trans (evalMono p ((Nat.le_add_left _ _).trans ha))
  have hc : WordOrthogonalRatio.cost (columns B U j) (orth B U k) +
      EncodingSize.rational (coeff B U j k) ≤ c.eval s := by
    rw [show c.eval s = q.eval (a.eval s + b.eval s) by simp only [c,eval_comp,eval_add]]
    exact (hq _ _).trans (evalMono q (Nat.add_le_add
      ((WordTableLimit.entry _ j).trans ((Nat.le_add_left _ _).trans ha))
      ((WordTableLimit.entry _ k).trans ((Nat.le_add_left _ _).trans hb))))
  obtain ⟨t,ht,hu⟩ := hr (coeff B U j k)
  rw [ClosestInteger.execution] at ht
  have hd := (Prod.mk.inj (Option.some.inj ht)).2.le.trans
    (hu.trans (evalMono r ((Nat.le_add_left _ _).trans hc)))
  have he := (AnswerSize.round_size (coeff B U j k)).trans ((Nat.le_add_left _ _).trans hc)
  have hf := (WordShear.bound U j k (round (coeff B U j k))).trans
    (evalMono WordShear.envelope (Nat.add_le_add (Nat.le_add_left _ B.encodingSize) he))
  simp only [b,c,eval_comp,eval_add,eval_X] at hb hc hd hf ⊢
  unfold shearCost RationalSweep.shear
  unfold s at *
  omega

theorem column_bound (n m : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis n) (U : Change n)
    (j : Fin n), columnCost B U j m + matrixSize (RationalSweep.column B U j m) ≤
      p.eval (B.encodingSize + matrixSize U) := by
  induction m with
  | zero =>
    refine ⟨X,?_⟩
    intro B U j
    simp [columnCost,RationalSweep.column]
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := shear_bound n
    refine ⟨p + q.comp (X+p),?_⟩
    intro B U j
    have ht := hp B U j
    simp only [columnCost,RationalSweep.column,eval_add,eval_comp,eval_X]
    by_cases hm : m < j.val
    · rw [dif_pos hm,dif_pos hm]
      have h := (hq B (RationalSweep.column B U j m) j ⟨j.val-(m+1),by omega⟩).trans
        (evalMono q (Nat.add_le_add (Nat.le_add_right _ (matrixSize U))
          ((Nat.le_add_left _ _).trans ht)))
      omega
    · rw [dif_neg hm,dif_neg hm]
      omega

theorem prefix_bound (n m : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis n) (U : Change n),
    cost B U m + matrixSize (RationalSweep.sweep B U m) ≤
      p.eval (B.encodingSize + matrixSize U) := by
  induction m with
  | zero =>
    refine ⟨X,?_⟩
    intro B U
    simp [cost,RationalSweep.sweep]
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := column_bound n m
    refine ⟨p + q.comp (X+p),?_⟩
    intro B U
    have ht := hp B U
    simp only [cost,RationalSweep.sweep,eval_add,eval_comp,eval_X]
    by_cases hm : m < n
    · rw [dif_pos hm,dif_pos hm]
      have h := (hq B (RationalSweep.sweep B U m) ⟨m,hm⟩).trans
        (evalMono q (Nat.add_le_add (Nat.le_add_right _ (matrixSize U))
          ((Nat.le_add_left _ _).trans ht)))
      omega
    · rw [dif_neg hm,dif_neg hm]
      omega

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis n) (U : Change n),
    WordSweep.cost B U n + matrixSize (RationalSweep.sweep B U n) ≤
      p.eval (B.encodingSize + matrixSize U) :=
  prefix_bound n n

end FlatnessBits.WordSweepLimit
