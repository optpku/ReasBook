/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardRounding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_AxisFinish

namespace FlatnessBits.Forward
open scoped Matrix
open FlatnessSupport BallGain Columns
open Binary BitRoutine FieldOps FieldOffset
open GraphJoin (concat together)
open AxisVisit (each each_spec)
open AxisProduct (packet skip)
open DescentPacket (wrap framed)
open QueueCount (marks)
open MatrixCommit (copyBits copy_spec)
open VertexQuotient (literal constantQ)
attribute [local irreducible] SharpChoice.choose AxisVisit.each AxisProduct.entry
  FieldOffset.cell FieldOffset.offset AxisInverse.sameIndex GaugeProduct.difference
  UpdateCode.totalDiv
variable {n : ℕ}

open FlatnessGeometry Conforti96 Polynomial AxisCost
attribute [local irreducible] program AxisAnswer.routine

/-- Both measured intervals for the same polytope and certificate.
The cost of producing the change of coordinates between them is still separate. -/
theorem stages : ∃ p : Polynomial ℕ, ∀ {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (C : Shape d) (a : Fin d → ℚ) (h : IsUnit C.det)
      (V : ZMatrix d) (s t u : ℕ)
      (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))),
      E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
      rational_matrix_polyhedron A b ⊆ E C a ∧
      Trace program (system A b) (system (innerMatrix C) a) t ∧
      PrintedRun.run (⟨innerMatrix C, innerMatrix_nonsingular h⟩ : RationalBasis d) =
        some (V,s) ∧ IsUnit V.det ∧
      Trace AxisAnswer.routine (AxisPair.input V⁻¹ V (innerMatrix C) a) (encodeCertificate c) u ∧
      (system A b).length + t + (system (innerMatrix C) a).length +
        ((AxisPair.input V⁻¹ V (innerMatrix C) a).length + u) ≤
          p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := measured
  obtain ⟨q,hq⟩ := AxisFinish.certified
  refine ⟨p + q.comp p,?_⟩
  intro m d A b hi hc
  obtain ⟨t,ht,⟨C,a,h,hin,hout,he,_⟩,hb⟩ := hp A b hi hc
  rw [he] at ht hb
  obtain ⟨V,s,u,c,hv,hu,hs,hl⟩ := hq (innerMatrix C) a (innerMatrix_nonsingular h)
  refine ⟨C,a,h,V,s,t,u,liftCertificate h hin hout c,hin,hout,ht,hv,hu,?_,?_⟩
  · rw [encodeCertificate,liftCertificate_preserves_data]
    exact hs
  · rw [eval_add,eval_comp]
    refine Nat.add_le_add hb (hl.trans (evalMono _ ?_))
    exact (size_bounds (innerMatrix C) a).1.trans ((Nat.le_add_left _ _).trans hb)

end FlatnessBits.Forward
