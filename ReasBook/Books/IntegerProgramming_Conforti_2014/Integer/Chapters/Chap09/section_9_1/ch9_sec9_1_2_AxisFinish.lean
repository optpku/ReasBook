/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisPairCost

/-! The terminal tape of the textbook procedure, including both changes.
The measured interval starts at this tape and ends with the certificate.
In particular, producing the tape is not included in the interval. -/
namespace FlatnessBits.AxisFinish
open Columns Polynomial AxisCost AxisPair Conforti96 FlatnessGeometry FromReduction
open AxisAnswer (routine)
attribute [local irreducible] AxisAnswer.routine

theorem on_output : ∃ p : Polynomial ℕ, ∀ {d : ℕ}
    (B : RationalBasis d) (a : Fin d → ℚ) (V : ZMatrix d) (s : ℕ),
    PrintedRun.run B = some (V,s) →
    ∃ t, Trace routine (input V⁻¹ V B.basisMatrix a)
        (encodeAnswer (solve B.basisMatrix a V⁻¹ V)) t ∧
      (input V⁻¹ V B.basisMatrix a).length + t ≤
        p.eval (rational_linear_system_encoding_size B.basisMatrix a) := by
  obtain ⟨q,hq⟩ := AxisPairCost.terminal
  obtain ⟨p,hp⟩ := routine.polynomial
  refine ⟨q + p.comp q,?_⟩
  intro d B a V s h
  obtain ⟨t,ht,hb⟩ := exact_steps (AxisAnswer.output V⁻¹ V B.basisMatrix a)
  have hl := hq B a V s h
  rw [← hp] at hb
  refine ⟨t,ht,?_⟩
  rw [eval_add,eval_comp]
  exact Nat.add_le_add hl (hb.trans (evalMono _ hl))

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ}
    (M : Shape d) (a : Fin d → ℚ) (hm : IsUnit M.det),
    ∃ (V : ZMatrix d) (s t : ℕ) (c : Cert (E M a)),
      PrintedRun.run (⟨M,hm⟩ : RationalBasis d) = some (V,s) ∧
      IsUnit V.det ∧ Trace routine (input V⁻¹ V M a) (encodeSharp c) t ∧
      (input V⁻¹ V M a).length + t ≤ p.eval (rational_linear_system_encoding_size M a) := by
  obtain ⟨p,hp⟩ := on_output
  refine ⟨p,?_⟩
  intro d M a hm
  let B : RationalBasis d := ⟨M,hm⟩
  obtain ⟨V,s,hv,he,_,hs,hf,_⟩ := PrintedRun.finished B
  obtain ⟨t,ht,hb⟩ := hp B a V s he
  obtain ⟨c,hc⟩ := solve_correct M a V⁻¹ V hm (Matrix.nonsing_inv_mul V hv)
    (Matrix.mul_nonsing_inv V hv) (of_printed B V hv ⟨hs,hf⟩)
  refine ⟨V,s,t,c,he,hv,?_,hb⟩
  rw [← hc]
  exact ht

theorem lifted : ∃ p : Polynomial ℕ, ∀ {d : ℕ}
    (M : Shape d) (a : Fin d → ℚ) (hm : IsUnit M.det),
    ∃ (V : ZMatrix d) (s t : ℕ) (y : Bits),
      PrintedRun.run (⟨innerMatrix M,innerMatrix_nonsingular hm⟩ : RationalBasis d) =
        some (V,s) ∧
      Trace routine (input V⁻¹ V (innerMatrix M) a) y t ∧
      (input V⁻¹ V (innerMatrix M) a).length + t ≤
        p.eval (rational_linear_system_encoding_size M a) ∧
      ∀ P : Set (Fin d → ℝ), E (innerMatrix M) a ⊆ P → P ⊆ E M a →
        ∃ c : Sum (IntegralPointCertificate P) (FlatDirectionCertificate P),
          y = encodeCertificate c := by
  obtain ⟨p,hp⟩ := certified
  refine ⟨p.comp (2 * X + X * (X * (2 * (X + 1) + 1))),?_⟩
  intro d M a hm
  obtain ⟨V,s,t,c,he,_,ht,hb⟩ := hp (innerMatrix M) a (innerMatrix_nonsingular hm)
  refine ⟨V,s,t,encodeSharp c,he,ht,hb.trans ?_,?_⟩
  · rw [eval_comp]
    apply evalMono
    simp only [eval_add,eval_mul,eval_ofNat,eval_one,eval_X,rational_linear_system_encoding_size]
    have hd := vector_size_ge a
    have h := InnerLength.scaled M
    have hk : d ≤ rational_matrix_encoding_size M + EncodingSize.rationalVector a := by omega
    have hq : d * (d * (2 * (d + 1) + 1)) ≤
        (rational_matrix_encoding_size M + EncodingSize.rationalVector a) *
        ((rational_matrix_encoding_size M + EncodingSize.rationalVector a) *
        (2 * (rational_matrix_encoding_size M + EncodingSize.rationalVector a + 1) + 1)) := by
      gcongr
    omega
  · intro P hin hout
    exact ⟨liftCertificate hm hin hout c,by
      rw [encodeCertificate,liftCertificate_preserves_data]; rfl⟩

end FlatnessBits.AxisFinish
