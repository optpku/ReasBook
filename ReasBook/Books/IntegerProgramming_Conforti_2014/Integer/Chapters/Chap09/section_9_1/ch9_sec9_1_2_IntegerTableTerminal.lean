/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableInverse

namespace FlatnessBits.IntegerTable
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open AxisVisit (table table_spec)
open AxisProduct (skip)
open VertexTuples (blocks)
open MatrixCommit (copyBits copy_spec)
open GraphJoin (concat together)
open DescentPacket (framed wrap)
open WordUnimodularInverse (cast)
open Forward.Elim (square square_ok convertShape convert_ok)
attribute [local irreducible] AxisVisit.table AxisPair.fetch AxisState.center
  FieldOffset.cell GaugeCheck.cast Forward.Elim.square Forward.Elim.convertShape
variable {n : ℕ}

open AxisCost Polynomial Conforti96 FromReduction
attribute [local irreducible] pair answer

/-- The input to this interval has only the forward integer table. -/
theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ}
    (M : Shape d) (a : Fin d → ℚ) (hm : IsUnit M.det),
    ∃ (V : ZMatrix d) (s t : ℕ) (c : Cert (E M a)),
      PrintedRun.run (⟨M,hm⟩ : RationalBasis d) = some (V,s) ∧ IsUnit V.det ∧
      Trace answer (state V M a) (encodeSharp c) t ∧
      (state V M a).length + t + (encodeSharp c).length ≤
        p.eval (rational_linear_system_encoding_size M a) := by
  obtain ⟨q,hq⟩ := AxisPairCost.terminal
  obtain ⟨p,hp⟩ := answer.polynomial
  refine ⟨q + p.comp q + p.comp q,?_⟩
  intro d M a hm
  let B : RationalBasis d := ⟨M,hm⟩
  obtain ⟨V,s,hv,he,_,hs,hf,_⟩ := PrintedRun.finished B
  obtain ⟨c,hc⟩ := solve_correct M a V⁻¹ V hm (Matrix.nonsing_inv_mul V hv)
    (Matrix.mul_nonsing_inv V hv) (of_printed B V hv ⟨hs,hf⟩)
  have h := answer_ok V M a hv
  rw [hc] at h
  obtain ⟨t,ht,hb⟩ := exact_steps h
  have hl : (state V M a).length ≤ q.eval (rational_linear_system_encoding_size M a) :=
    by
      apply le_trans _ (hq B a V s he)
      rw [AxisPair.input,List.length_append]
      exact Nat.le_add_left _ _
  rw [← hp] at hb
  have hu := hb.trans (evalMono _ hl)
  refine ⟨V,s,t,c,he,hv,ht,?_⟩
  rw [eval_add,eval_add,eval_comp]
  exact Nat.add_le_add (Nat.add_le_add hl hu) (ht.2.1.le.trans hu)

end FlatnessBits.IntegerTable
