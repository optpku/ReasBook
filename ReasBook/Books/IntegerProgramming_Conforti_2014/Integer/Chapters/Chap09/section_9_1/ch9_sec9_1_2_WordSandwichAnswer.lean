/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordCenters
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordScale

/-! Pass the word result through the geometric inclusions of Theorem
9.7(2). A uniform bound covers scaling and the arithmetic after reduction.
It excludes finding the rounding and producing the change matrices. -/
namespace FlatnessBits.WordSandwichAnswer
open Columns Polynomial FlatnessSupport FlatnessGeometry
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ)

noncomputable def scaleCost : Polynomial ℕ :=
  X * (X * WordPolynomial.limit (2*3 + (2*(X+1)+1) + X + 6))

noncomputable def innerSize : Polynomial ℕ :=
  2*X + X*(X*(2*(X+1)+1)) + X

theorem scale_bound :
    WordScale.cost C ≤ scaleCost.eval (rational_linear_system_encoding_size C a) ∧
    rational_linear_system_encoding_size (innerMatrix C) a ≤
      innerSize.eval (rational_linear_system_encoding_size C a) := by
  let s := rational_linear_system_encoding_size C a
  have hm : rational_matrix_encoding_size C ≤ s := Nat.le_add_right _ _
  have ha : EncodingSize.rationalVector a ≤ s := Nat.le_add_left _ _
  have hn := (vector_size_ge a).trans ha
  have h : EncodingSize.rational ((n : ℚ)+1) ≤ 2*3+(2*(s+1)+1) := by
    have h' := InnerLength.scaled_entry n 1
    rw [mul_one, show EncodingSize.rational 1 = 3 by decide] at h'
    exact h'.trans (by gcongr)
  constructor
  · apply (WordScale.bound C a).trans
    change (WordScale.envelope n).eval s ≤ scaleCost.eval s
    simp only [WordScale.envelope,scaleCost,WordPolynomial.limit_eval,eval_mul,eval_C,
      eval_X,eval_add,eval_ofNat,eval_one]
    apply Nat.mul_le_mul hn
    apply Nat.mul_le_mul hn
    exact FractionCost.mono (by omega)
  · apply (Nat.add_le_add (InnerLength.scaled C) ha).trans
    change _ ≤ innerSize.eval s
    simp only [innerSize,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
    gcongr

def run (U V : ZMatrix n) : Option (Bits × ℕ) := do
  let (D,t) ← WordScale.run C
  let (w,u) ← WordPostBits.run D a U V
  return (w,t+u)

theorem all_sandwiches : ∃ p : Polynomial ℕ, ∀ {k : ℕ} (D : Shape k), IsUnit D.det →
    ∃ U V : ZMatrix k, U * V = 1 ∧ V * U = 1 ∧ ProductBound (change (innerMatrix D) V) ∧
      ∀ (b : Fin k → ℚ) (P : Set (Fin k → ℝ)), E (innerMatrix D) b ⊆ P → P ⊆ E D b →
      ∃ (c : Sum (IntegralPointCertificate P) (FlatDirectionCertificate P)) (t : ℕ),
        run D b U V = some (encodeCertificate c,t) ∧
        t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := WordPostBits.certified
  refine ⟨scaleCost + p.comp innerSize, ?_⟩
  intro k D hd
  obtain ⟨U,V,hu,hv,hb,hs⟩ := FromReduction.all_sandwiches D hd
  refine ⟨U,V,hu,hv,hb,fun b P hi ho ↦ ?_⟩
  obtain ⟨c,hc⟩ := hs b P hi ho
  obtain ⟨t,ht,ht'⟩ := hp _ b U V (innerMatrix_nonsingular hd) hu hv hb
  refine ⟨c,WordScale.cost D + t,?_,?_⟩
  · simp [run,WordScale.execution,ht,hc]
  · obtain ⟨hw,hz⟩ := scale_bound D b
    rw [eval_add,eval_comp]
    exact Nat.add_le_add hw (ht'.trans (evalMono p hz))

end FlatnessBits.WordSandwichAnswer
