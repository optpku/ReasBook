/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SweepWidth

/-! Use the uniform column bound in the existing word procedures. -/
namespace FlatnessBits.SingleUniform
open Conforti96 RationalOrthogonal Polynomial RestoreSize
open WordSweep in
theorem shear_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (U : Change n)
    (j k : Fin n), shearCost B U j k + matrixSize (RationalSweep.shear B U j k) + EncodingSize.rational (coeff B U j k) ≤
      p.eval (B.encodingSize + matrixSize U) := by
  obtain ⟨p,hp⟩ := TableUniform.certified
  obtain ⟨q,hq⟩ := WordVectorLimit.projection
  obtain ⟨r,hr⟩ := ClosestInteger.certified
  let a := WordBasisColumns.envelope
  let b := p.comp a
  let c := q.comp (a+b)
  refine ⟨a + b + c + r.comp c + WordShear.envelope.comp (X+c) + c,?_⟩
  intro n B U j k
  let s := B.encodingSize + matrixSize U
  have ha : WordBasisColumns.cost B U + WordTableLimit.size (columns B U) ≤ a.eval s :=
    WordBasisColumns.bound B U
  have hb : WordOrthogonalTable.cost (columns B U) n + WordTableLimit.size (orth B U) ≤
      b.eval s := by
    rw [show b.eval s = p.eval (a.eval s) from eval_comp]
    exact (hp _ n).trans (evalMono p ((Nat.le_add_left _ _).trans ha))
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

open RationalAdjacent WordAdjacent WordTableLimit EncodingSize WordAdjacentLimit in
theorem adjacent_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (U : Change n),
    cost B U ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,hp⟩ := TableUniform.certified
  obtain ⟨q,hq⟩ := search_bound
  let a := WordBasisColumns.envelope
  let b := p.comp a
  refine ⟨a + b + X * q.comp (a+b),?_⟩
  intro n B U
  let s := B.encodingSize + RestoreSize.matrixSize U
  have ha : WordBasisColumns.cost B U + size (columns B U) ≤ a.eval s :=
    WordBasisColumns.bound B U
  have hb : WordOrthogonalTable.cost (columns B U) n + size (orth B U) ≤ b.eval s := by
    rw [show b = p.comp a from rfl,eval_comp]
    exact (hp _ n).trans (evalMono _ (show size (columns B U) ≤ a.eval s by omega))
  simp only [cost,eval_add,eval_mul,eval_comp,eval_X]
  refine Nat.add_le_add (Nat.add_le_add (by exact (Nat.le_add_right _ _).trans ha)
    (by exact (Nat.le_add_right _ _).trans hb)) ((hq B U _).trans ?_)
  rw [List.length_finRange]
  have hn := Conforti96.PrintedLength.dimension B
  refine Nat.mul_le_mul (show n - 1 ≤ B.encodingSize + RestoreSize.matrixSize U by omega) (evalMono q (Nat.add_le_add
    ((Nat.le_add_left _ _).trans ha) ((Nat.le_add_left _ _).trans hb)))

end FlatnessBits.SingleUniform
