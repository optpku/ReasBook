/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerTableSpace

namespace FlatnessBits.IntegerTable.Rows
open scoped Matrix
open FlatnessSupport FlatnessGeometry Columns
open Binary BitRoutine FieldOps FieldOffset
open SharpState (state entries)
open Conforti96.RationalOrthogonal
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

open Forward (tape)
open QueueCount (marks)
open AxisProduct (packet)
open Polynomial AxisCost

attribute [local irreducible] tick Forward.prepare

def budget (q : Polynomial ℕ) (l : ℕ) := (l+1)*tick.fuel (room l (q.eval l))

theorem budget_poly (q : Polynomial ℕ) : ∃ p : Polynomial ℕ, ∀ l, p.eval l = budget q l := by
  obtain ⟨p,hp⟩ := tick.polynomial
  refine ⟨(X + 1) * p.comp (room X q),?_⟩
  intro l
  simp only [eval_mul,eval_add,eval_X,eval_one,eval_ofNat,eval_comp,budget,room,hp]

def loop (q : Polynomial ℕ) := Iterate.routine tick.code (budget q) (budget_poly q)
def build (q : Polynomial ℕ) := Forward.prepare.seq (loop q)

theorem build_ok {q : Polynomial ℕ} (hq : Fits q) (D : Shape n) (x : Fin n → ℚ) :
    (build q).Emits (system D x) (system (partialM D n) x) := by
  refine chain (Forward.prepare_ok D x) ?_
  let l := (tape n 0 D x 0).length
  have hs : rational_linear_system_encoding_size D x ≤ l := by
    apply (size_bounds D x).1.trans
    simp only [l,tape,packet,List.length_append,SystemFrames.frame_length]
    omega
  have hn : n ≤ l := (vector_size_ge x).trans ((Nat.le_add_left _ _).trans hs)
  have h := path D x hq hs n 0 rfl
  have hb := state_bound D x hq hs 0 n (Nat.zero_add _)
  rw [show partialM D 0 = 0 from rfl] at h
  obtain ⟨k,he,hk⟩ := RowLoop.price (stop_ok D x (partialM D n) n) hb
  obtain ⟨t,ht,hc⟩ := h (.last he)
  apply Iterate.emits tick.code (budget_poly q) ht
  rw [budget,add_mul,one_mul]
  exact hc.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) hk)

attribute [local irreducible] build

theorem uniform : ∃ q p : Polynomial ℕ, Fits q ∧ ∀ {d : ℕ}
    (D : Shape d) (x : Fin d → ℚ), ∃ t,
    Trace (build q) (system D x) (system (partialM D d) x) t ∧
    (system D x).length + t + (system (partialM D d) x).length ≤
      p.eval (rational_linear_system_encoding_size D x) := by
  obtain ⟨q,hq⟩ := fits
  obtain ⟨p,hp⟩ := (build q).polynomial
  refine ⟨q,(X+p+p).comp (7*X+2),hq,?_⟩
  intro d D x
  obtain ⟨t,ht,hb⟩ := exact_steps (build_ok hq D x)
  refine ⟨t,ht,?_⟩
  have he (l : ℕ) : (7*X+2 : Polynomial ℕ).eval l = 7*l+2 := by simp
  rw [eval_comp,he]
  apply le_trans _ (evalMono (X+p+p) (shape_length D x))
  rw [eval_add,eval_add,eval_X,hp]
  exact Nat.add_le_add (Nat.add_le_add le_rfl hb) (ht.2.1.le.trans hb)

end FlatnessBits.IntegerTable.Rows
