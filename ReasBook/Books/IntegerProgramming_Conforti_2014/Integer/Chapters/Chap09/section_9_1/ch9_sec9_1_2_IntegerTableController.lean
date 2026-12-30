/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTablePath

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

def fits (p q : Polynomial ℕ) : Prop :=
  ∀ {d : ℕ} (D : RationalBasis d) (b : Fin d → ℚ),
    let l := (state 1 D.basisMatrix b).length
    index D ≤ p.eval l ∧ ∀ k < index D, (before D b k).length ≤ q.eval l

theorem sizes : ∃ p q, fits p q := by
  obtain ⟨p,hp⟩ := PrintedTermination.iterations
  obtain ⟨q,hq⟩ := PrintedStateSize.width
  refine ⟨p,q,?_⟩
  intro d D b l
  have hl : rational_linear_system_encoding_size D.basisMatrix b ≤ l := by
    apply (size_bounds _ _).1.trans
    rw [show l = (state 1 D.basisMatrix b).length from rfl,SharpState.size]
    omega
  have he : D.encodingSize ≤ l := (Nat.le_add_right _ _).trans hl
  exact ⟨(hp D).trans (evalMono _ he),fun k _ => (hq D b k).trans (evalMono _ hl)⟩

variable (p q : Polynomial ℕ) (g : BitRoutine)
def allowance (l : ℕ) := p.eval l * g.fuel (q.eval l)

theorem allowance_poly : ∃ r : Polynomial ℕ, ∀ l, r.eval l = allowance p q g l := by
  obtain ⟨f,hf⟩ := g.polynomial
  exact ⟨p * f.comp q,fun l => by rw [eval_mul,eval_comp,hf]; rfl⟩

def generate := beginTable.seq (Iterate.routine g.code (allowance p q g) (allowance_poly p q g))
def full := (generate p q g).seq answer

theorem generated (hp : fits p q) (hg : Performs B a g) :
    (generate p q g).Emits (system B.basisMatrix a)
      (state (matrixAt B (index B)) B.basisMatrix a) := by
  obtain ⟨hi,hw⟩ := hp B a
  obtain ⟨t,ht,hb⟩ := trace B a hg hw
  exact chain (begin_ok _ _) (Iterate.emits _ (allowance_poly p q g) ht
    (hb.trans (Nat.mul_le_mul_right _ hi)))

open FromReduction
theorem full_ok (hp : fits p q) (hg : Performs B a g) :
    ∃ c : Cert (E B.basisMatrix a), (full p q g).Emits (system B.basisMatrix a) (encodeSharp c) := by
  let V := matrixAt B (index B)
  have hv := valid B (index B)
  have hm : IsUnit B.basisMatrix.det := B.2
  obtain ⟨c,hc⟩ := solve_correct B.basisMatrix a V⁻¹ V hm (Matrix.nonsing_inv_mul V hv)
    (Matrix.mul_nonsing_inv V hv) (of_printed B V hv (PrintedTermination.reduced B))
  refine ⟨c,?_⟩
  rw [← hc]
  exact chain (generated B a p q g hp hg) (answer_ok V B.basisMatrix a hv)

end FlatnessBits.IntegerTable
