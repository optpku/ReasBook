/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedVectorWriter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.ChangeSize

/-! Write the computed signed answer, then eliminate the sizes of both
change matrices from the bound, using the existing textbook estimates.
This does not construct those matrices. -/
namespace FlatnessBits.WordPostBits
open Columns RestoreSize Polynomial FlatnessSupport FlatnessGeometry
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ) (U V : ZMatrix n)

def run : Option (Bits × ℕ) := do
  let (x,t) ← WordPost.run C a U V
  let (w,u) := SignedVectorWriter.result x
  return (w,t+u)

theorem written : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (D : Shape k) (b : Fin k → ℚ)
    (M N : ZMatrix k), ∃ t, run D b M N = some (encodeAnswer (FromReduction.solve D b M N),t) ∧
      t ≤ p.eval (WordPost.size D b M N) := by
  obtain ⟨p,hp⟩ := WordPost.certified
  refine ⟨p + SignedVectorWriter.budget.comp (2*(WordRoundPoint.output + X)+1), ?_⟩
  intro k D b M N
  obtain ⟨t,ht,hb⟩ := hp D b M N
  let s := WordPost.size D b M N
  have hs : rational_linear_system_encoding_size D b ≤ s := by unfold s WordPost.size; omega
  have ha := (show EncodingSize.rationalVector b ≤ rational_linear_system_encoding_size D b from
    Nat.le_add_left _ _).trans hs
  have hu : matrixSize M ≤ s := by unfold s WordPost.size; omega
  have hv : matrixSize N ≤ s := Nat.le_add_left _ _
  have hz := (WordRoundPoint.lengths b M N ha hu hv).2
  have hx : max (AnswerSize.pointBound b M N) (matrixSize M) ≤
      WordRoundPoint.output.eval s + s :=
    max_le (hz.trans (Nat.le_add_right _ _)) (hu.trans (Nat.le_add_left _ _))
  obtain ⟨u,hu',_,hu''⟩ := SignedVectorWriter.certified (FromReduction.solve D b M N)
  refine ⟨t+u,?_,?_⟩
  · simp [run,ht,hu']
  · rw [eval_add,eval_comp]
    refine Nat.add_le_add hb (hu''.trans (evalMono _ ?_))
    have h := AnswerSize.output_bits b M N D
    simp only [eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
    unfold s at hx
    omega

noncomputable def budget : Polynomial ℕ :=
  let e : Polynomial ℕ := X+(X+(X*X+X))
  X + X*(X*(e+2)) + X*(X*((X+e)*X+2))

theorem original (hc : IsUnit C.det) (hu : U * V = 1) (hv : V * U = 1)
    (hp : ProductBound (change C V)) :
    WordPost.size C a U V ≤ budget.eval (rational_linear_system_encoding_size C a) := by
  let B : RationalBasis n := ⟨C,hc⟩
  obtain ⟨hm,hn⟩ := ChangeSize.matrix_sizes B U V hu hv hp
  let s := rational_linear_system_encoding_size C a
  have hB : B.encodingSize ≤ s := Nat.le_add_right _ _
  have ha : EncodingSize.rationalVector a ≤ s := Nat.le_add_left _ _
  have hd := (vector_size_ge a).trans ha
  apply (Nat.add_le_add (Nat.add_le_add (le_refl s) hm) hn).trans
  change _ ≤ budget.eval s
  simp only [ChangeSize.rowBound,ChangeSize.changeBound,ChangeSize.exponent,budget,
    eval_add,eval_mul,eval_X,eval_ofNat]
  gcongr

theorem certified : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (D : Shape k) (b : Fin k → ℚ)
    (M N : ZMatrix k), IsUnit D.det → M * N = 1 → N * M = 1 → ProductBound (change D N) →
    ∃ t, run D b M N = some (encodeAnswer (FromReduction.solve D b M N),t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := written
  refine ⟨p.comp budget, ?_⟩
  intro k D b M N hd hu hv hb
  obtain ⟨t,ht,h⟩ := hp D b M N
  refine ⟨t, ht, ?_⟩
  rw [eval_comp]
  exact h.trans (evalMono p (original D b M N hd hu hv hb))

end FlatnessBits.WordPostBits
