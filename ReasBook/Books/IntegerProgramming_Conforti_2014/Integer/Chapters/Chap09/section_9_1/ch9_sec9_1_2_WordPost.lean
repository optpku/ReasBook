/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordRoundPoint
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordLongest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPointCost

/-! Remark 9.9 after change of coordinates. On a successful membership
test no column comparisons are executed. This subtotal excludes the
production of the change matrices, word preparation and host control. -/
namespace FlatnessBits.WordPost
open Columns EncodingSize RestoreSize Polynomial
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ) (U V : ZMatrix n)

def run : Option (Sum (Fin n → ℤ) (Fin n → ℤ) × ℕ) := do
  let (z,t) ← WordRoundPoint.run a U V
  let (ok,u) ← WordMembership.ellipsoid (WordPoint.input z) C a
  if ok then return (.inl z,t+u)
  else
    let (j,v) ← WordLongest.run C V
    match j with
    | none => return (.inl z,t+u+v)
    | some i => return (.inr (U i),t+u+v)

def size := rational_linear_system_encoding_size C a + matrixSize U + matrixSize V

theorem bounds :
    WordCoordinates.size a U + matrixSize V ≤ size C a U V ∧
    PointTest.inputSize C a (RoundPoint.point a U V) ≤
      size C a U V + WordRoundPoint.output.eval (size C a U V) ∧
    rational_matrix_encoding_size C + matrixSize V ≤ size C a U V := by
  have hs : rational_linear_system_encoding_size C a ≤ size C a U V := by unfold size; omega
  have ha := (show rationalVector a ≤ rational_linear_system_encoding_size C a from
    Nat.le_add_left _ _).trans hs
  have hu : matrixSize U ≤ size C a U V := by unfold size; omega
  have hv : matrixSize V ≤ size C a U V := Nat.le_add_left _ _
  have hz := (AnswerSize.point_size a U V).trans (WordRoundPoint.lengths a U V ha hu hv).2
  refine ⟨?_,Nat.add_le_add hs hz,?_⟩ <;>
    simp only [WordCoordinates.size,size,rational_linear_system_encoding_size] <;> omega

theorem certified : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (D : Shape k) (b : Fin k → ℚ)
    (M N : ZMatrix k), ∃ t, run D b M N = some (FromReduction.solve D b M N,t) ∧
      t ≤ p.eval (size D b M N) := by
  obtain ⟨p,hp⟩ := WordRoundPoint.certified
  obtain ⟨q,hq⟩ := WordPointCost.certified
  obtain ⟨r,hr⟩ := WordLongest.certified
  refine ⟨p + q.comp (X+WordRoundPoint.output) + r, ?_⟩
  intro k D b M N
  obtain ⟨t,ht,ht'⟩ := hp b M N
  obtain ⟨u,hu,hu'⟩ := hq D b (RoundPoint.point b M N)
  obtain ⟨hts,hus,hvs⟩ := bounds D b M N
  have htu := Nat.add_le_add (ht'.trans (evalMono p hts)) (hu'.trans (evalMono q hus))
  simp only [eval_add, eval_comp, eval_X]
  cases h : PointTest.check D b (RoundPoint.point b M N)
  · obtain ⟨v,hv,hv'⟩ := hr D N
    refine ⟨t+u+v, ?_, Nat.add_le_add htu (hv'.trans (evalMono r hvs))⟩
    cases j : longest (change D N) <;>
      simp [run,ht,hu,h,hv,j,FromReduction.solve]
  · refine ⟨t+u, ?_, htu.trans (Nat.le_add_right _ _)⟩
    simp [run,ht,hu,h,FromReduction.solve]

end FlatnessBits.WordPost
