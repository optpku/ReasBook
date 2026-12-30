/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordAdjacent
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordTableLimit

/-! For each fixed dimension, bound arithmetic charged by the ordered
adjacent test, including construction of both tables. -/
namespace FlatnessBits.WordAdjacentLimit
open Conforti96 RationalOrthogonal RationalAdjacent
open WordAdjacent WordTableLimit EncodingSize Polynomial

theorem check_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (x z y : Vec n) (s : ℕ),
    rationalVector x ≤ s → rationalVector z ≤ s → rationalVector y ≤ s →
    checkCost x z y ≤ p.eval s := by
  obtain ⟨p,hp⟩ := WordVectorLimit.projection
  obtain ⟨q,hq⟩ := WordVectorLimit.step
  obtain ⟨r,hr⟩ := WordVectorLimit.compare
  let a := p.comp (X + X)
  let b := ReducedValue.limit.comp (a + 8) + 2*(a + 8)
  let c := q.comp (X + X + b)
  refine ⟨a + b + c + r.comp (c + X),?_⟩
  intro n x z y s hx hz hy
  have h₁ : WordOrthogonalRatio.cost x y + EncodingSize.rational (ratio x y) ≤ a.eval s := by
    rw [show a = p.comp (X + X) from rfl,eval_comp,eval_add,eval_X]
    exact (hp x y).trans (evalMono _ (Nat.add_le_add hx hy))
  have h₂ : ReducedValue.cost (opposite (ratio x y)) + EncodingSize.rational (-(ratio x y)) ≤
      b.eval s := by
    have hw : FractionExpr.weight (opposite (ratio x y)) ≤ a.eval s + 8 := by
      simp only [opposite,FractionExpr.weight,show EncodingSize.rational 0 = 2 by decide]
      omega
    simp only [b,eval_add,eval_comp,eval_mul,eval_ofNat,← opposite_value (ratio x y)]
    exact Nat.add_le_add ((ReducedValue.bound _).trans (evalMono _ hw))
      ((VertexLength.reduced_size _).trans (Nat.mul_le_mul_left _ hw))
  have h₃ : WordOrthogonalStep.cost z y (-ratio x y) +
      rationalVector (z - (-ratio x y) • y) ≤ c.eval s := by
    simp only [c,eval_comp,eval_add,eval_X]
    exact (hq z y (-ratio x y)).trans (evalMono _ (by omega))
  have h₄ := (hr (z - (-ratio x y) • y) y).trans (evalMono r
    (show _ ≤ c.eval s + s by omega))
  simp only [checkCost,eval_add,eval_comp,eval_X]
  omega

theorem search_bound : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n)
    (U : Change n) (is : List (Fin (n - 1))),
    searchCost B U is ≤ is.length * p.eval (size (columns B U) + size (orth B U)) := by
  obtain ⟨p,hp⟩ := check_bound
  refine ⟨p,?_⟩
  intro n B U is
  induction is with
  | nil => simp [searchCost]
  | cons i is ih =>
    have hi := hp (columns B U (right n i)) (orth B U (right n i)) (orth B U (left n i))
      (size (columns B U) + size (orth B U))
      ((entry _ _).trans (Nat.le_add_right _ _))
      ((entry _ _).trans (Nat.le_add_left _ _))
      ((entry _ _).trans (Nat.le_add_left _ _))
    rw [List.length_cons,Nat.succ_mul,add_comm,searchCost,inspectCost]
    exact Nat.add_le_add hi (by split <;> omega)

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis n) (U : Change n),
    cost B U ≤ p.eval (B.encodingSize + RestoreSize.matrixSize U) := by
  obtain ⟨p,hp⟩ := WordTableLimit.certified n
  obtain ⟨q,hq⟩ := search_bound
  let a := WordBasisColumns.envelope
  let b := p.comp a
  refine ⟨a + b + C (n-1) * q.comp (a+b),?_⟩
  intro B U
  let s := B.encodingSize + RestoreSize.matrixSize U
  have ha : WordBasisColumns.cost B U + size (columns B U) ≤ a.eval s :=
    WordBasisColumns.bound B U
  have hb : WordOrthogonalTable.cost (columns B U) n + size (orth B U) ≤ b.eval s := by
    rw [show b = p.comp a from rfl,eval_comp]
    exact (hp _).trans (evalMono _ (show size (columns B U) ≤ a.eval s by omega))
  simp only [cost,eval_add,eval_mul,eval_comp,eval_C]
  refine Nat.add_le_add (Nat.add_le_add (by exact (Nat.le_add_right _ _).trans ha)
    (by exact (Nat.le_add_right _ _).trans hb)) ((hq B U _).trans ?_)
  rw [List.length_finRange]
  exact Nat.mul_le_mul_left _ (evalMono q (Nat.add_le_add
    ((Nat.le_add_left _ _).trans ha) ((Nat.le_add_left _ _).trans hb)))

end FlatnessBits.WordAdjacentLimit
