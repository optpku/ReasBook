/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableController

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

open Polynomial AxisCost Conforti96 RationalAdjacent PrintedHistory PrintedTermination
open PrintedTransition (nextWord)
attribute [local irreducible] beginTable answer changed
variable (B : RationalBasis n) (a : Fin n → ℚ)

open FromReduction
attribute [local irreducible] full generate PrintedTransition.body

theorem measured (p q : Polynomial ℕ) (g : BitRoutine) (hp : fits p q) :
    ∃ f : Polynomial ℕ, ∀ {d : ℕ} (D : RationalBasis d) (b : Fin d → ℚ),
      Performs D b g →
      ∃ (t : ℕ) (c : Cert (E D.basisMatrix b)),
        Trace (full p q g) (system D.basisMatrix b) (encodeSharp c) t ∧
        (system D.basisMatrix b).length + t + (encodeSharp c).length ≤
          f.eval (rational_linear_system_encoding_size D.basisMatrix b) := by
  obtain ⟨r,hr⟩ := (full p q g).polynomial
  refine ⟨(X+r+r).comp (7*X+2),?_⟩
  intro d D b hg
  obtain ⟨c,hc⟩ := full_ok D b p q g hp hg
  obtain ⟨t,ht,hb⟩ := exact_steps hc
  refine ⟨t,c,ht,?_⟩
  have he (l : ℕ) : (7*X+2 : Polynomial ℕ).eval l = 7*l+2 := by simp
  rw [eval_comp,he]
  apply le_trans _ (evalMono (X+r+r) (shape_length D.basisMatrix b))
  rw [eval_add,eval_add,eval_X,hr]
  exact Nat.add_le_add (Nat.add_le_add le_rfl hb) (ht.2.1.le.trans hb)

/-- The budgets for the number and width of iterations are dimension independent.
Here only the implementation of one iteration is still chosen at dimension d. -/
theorem by_dimension : ∃ p q, fits p q ∧ ∀ d, ∃ f : Polynomial ℕ,
    ∀ (D : RationalBasis d) (b : Fin d → ℚ),
      ∃ (t : ℕ) (c : Cert (E D.basisMatrix b)),
        Trace (full p q (PrintedTransition.body d)) (system D.basisMatrix b) (encodeSharp c) t ∧
        (system D.basisMatrix b).length + t + (encodeSharp c).length ≤
          f.eval (rational_linear_system_encoding_size D.basisMatrix b) := by
  obtain ⟨p,q,hp⟩ := sizes
  refine ⟨p,q,hp,?_⟩
  intro d
  obtain ⟨f,hf⟩ := measured p q (PrintedTransition.body d) hp
  exact ⟨f,fun D b => hf D b (on_history D b)⟩

theorem of_iteration {g : BitRoutine} (h : ∀ {d : ℕ} (D : RationalBasis d)
    (b : Fin d → ℚ), Performs D b g) :
    UniformEllipsoidFlatness ∧ UniformPolytopeFlatness := by
  obtain ⟨p,q,hp⟩ := sizes
  obtain ⟨r,hr⟩ := (full p q g).polynomial
  suffices he : UniformEllipsoidFlatness from ⟨he,Forward.compose he⟩
  refine ⟨⟨(full p q g).code,r⟩,?_⟩
  intro d M b hm
  obtain ⟨c,hc⟩ := full_ok ⟨M,hm⟩ b p q g hp (h _ _)
  exact ⟨c,to_solver r hr hc⟩

end FlatnessBits.IntegerTable
