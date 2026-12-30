/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionSize

/-! For each admissible system a polynomial-length record suffices for the
existing two-stack scan to emit a valid rounding in polynomial time.
Finding the record is a separate obligation. -/
namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Polynomial Columns AxisCost MomentBatch
attribute [local irreducible] scan MomentCode.routine

theorem packet_bound (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (M D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ) :
    (input A b [(M,D,a,w)]).length ≤
      80 * (MomentCode.size A b M a w + rational_matrix_encoding_size D) + 41 := by
  have ht := MomentCode.length A b M D a w
  simp [input,RowProduct.items,data,weightData,MomentCode.tape,AxisInner.input,
    SystemFrames.frame_length] at ht ⊢
  omega

theorem checked : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Candidate r d) (t : ℕ), good A b c = true ∧
      Trace scan (input A b [c]) (value c) t ∧ FrameRounding.Valid A b (value c) ∧
      (input A b [c]).length + t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨q,hq⟩ := compact_size
  obtain ⟨p,hp⟩ := scan.polynomial
  refine ⟨(X + p).comp (80 * q + 41),?_⟩
  intro r d A b hi hc
  obtain ⟨D,a,z,_,he,hb⟩ := hq A b hi hc
  let c : Candidate r d := (D⁻¹,D,a,z)
  have hg : good A b c = true := he
  have hl : (input A b [c]).length ≤ (80 * q + 41).eval
      (rational_linear_system_encoding_size A b) := by
    simp only [eval_mul,eval_add,eval_ofNat]
    exact (packet_bound A b D⁻¹ D a z).trans (by gcongr)
  have ho : output A b [c] = value c := by simp [output,hg]
  obtain ⟨t,ht,hf⟩ := exact_steps (scanned A b [c])
  rw [ho] at ht
  refine ⟨c,t,hg,ht,valid_output A b hg,?_⟩
  rw [eval_comp]
  apply le_trans _ (evalMono (X + p) hl)
  rw [eval_add,eval_X,hp]
  exact Nat.add_le_add le_rfl hf

end FlatnessBits.Precision
