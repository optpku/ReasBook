/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordUnimodularInverse
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSandwichAnswer

/-! One change matrix suffices for the postprocessing. Compute its inverse
and include the column solves in the fixed-dimension arithmetic bound.
Admissibility is a specification of the input, not a test run here. -/
namespace FlatnessBits.WordSingleChange
open Columns Polynomial FlatnessGeometry FlatnessSupport
variable {n : ℕ} (C : Shape n) (a : Fin n → ℚ) (V : ZMatrix n)

def run : Option (Bits × ℕ) := do
  let (U,t) ← WordUnimodularInverse.run V
  let (w,u) ← WordPostBits.run C a U V
  return (w,t+u)

theorem correct (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape k) (b : Fin k → ℚ)
    (N : ZMatrix k), Checked.admissible D N = true →
    ∃ t, run D b N = some (encodeAnswer (FromReduction.solve D b N⁻¹ N),t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := WordUnimodularInverse.certified k
  obtain ⟨q,hq⟩ := WordPostBits.certified
  refine ⟨p.comp WordPostBits.budget + q,?_⟩
  intro D b N h
  obtain ⟨hd,hn,hb⟩ := (Checked.admissible_iff D N).mp h
  have hl := Matrix.nonsing_inv_mul N hn
  have hr := Matrix.mul_nonsing_inv N hn
  obtain ⟨t,ht,ht'⟩ := hp N hn
  obtain ⟨u,hu,hu'⟩ := hq D b _ N hd hl hr hb
  refine ⟨t+u,?_,?_⟩
  · simp [run,ht,hu]
  · rw [eval_add,eval_comp]
    have hs := WordPostBits.original D b _ N hd hl hr hb
    exact Nat.add_le_add (ht'.trans (evalMono p ((Nat.le_add_left _ _).trans hs))) hu'

theorem all_centers (k : ℕ) : ∃ p : Polynomial ℕ, ∀ D : Shape k, IsUnit D.det →
    ∃ N : ZMatrix k, Checked.admissible D N = true ∧
    ∀ b : Fin k → ℚ, ∃ (c : FromReduction.Cert (E D b)) (t : ℕ),
      run D b N = some (encodeSharp c,t) ∧ t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := correct k
  refine ⟨p,?_⟩
  intro D hd
  obtain ⟨N,hn,hs⟩ := Checked.exists_run D hd
  refine ⟨N,hn,fun b ↦ ?_⟩
  obtain ⟨c,hc⟩ := hs b
  obtain ⟨t,ht,hb⟩ := hp D b N hn
  rw [Checked.run,if_pos hn,Checked.inverse_z N ((Checked.admissible_iff D N).mp hn).2.1,
    Option.some.injEq] at hc
  exact ⟨c,t,by rw [ht,hc],hb⟩

def sandwich : Option (Bits × ℕ) := do
  let (D,t) ← WordScale.run C
  let (w,u) ← run D a V
  return (w,t+u)

theorem all_sandwiches (k : ℕ) : ∃ p : Polynomial ℕ, ∀ D : Shape k, IsUnit D.det →
    ∃ N : ZMatrix k, Checked.admissible (innerMatrix D) N = true ∧
    ∀ (b : Fin k → ℚ) (P : Set (Fin k → ℝ)), E (innerMatrix D) b ⊆ P → P ⊆ E D b →
    ∃ (c : Sum (IntegralPointCertificate P) (FlatDirectionCertificate P)) (t : ℕ),
      sandwich D b N = some (encodeCertificate c,t) ∧
      t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := all_centers k
  refine ⟨WordSandwichAnswer.scaleCost + p.comp WordSandwichAnswer.innerSize,?_⟩
  intro D hd
  obtain ⟨N,hn,hs⟩ := hp _ (innerMatrix_nonsingular hd)
  refine ⟨N,hn,fun b P hi ho ↦ ?_⟩
  obtain ⟨c,t,ht,ht'⟩ := hs b
  refine ⟨liftCertificate hd hi ho c,WordScale.cost D+t,?_,?_⟩
  · rw [encodeCertificate,liftCertificate_preserves_data]
    simp [sandwich,WordScale.execution,ht]
    rfl
  · rw [eval_add,eval_comp]
    obtain ⟨hw,hz⟩ := WordSandwichAnswer.scale_bound D b
    exact Nat.add_le_add hw (ht'.trans (evalMono p hz))

end FlatnessBits.WordSingleChange
