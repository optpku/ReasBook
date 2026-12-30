/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardPath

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

open Polynomial
attribute [local irreducible] body prepare

def budget (l : ℕ) := (l+1)*body.fuel (cap l)
theorem budget_poly : ∃ p : Polynomial ℕ, ∀ l, p.eval l = budget l := by
  obtain ⟨p,hp⟩ := body.polynomial
  refine ⟨(X + 1) * p.comp (cap X),?_⟩
  intro l
  simp only [eval_mul,eval_add,eval_X,eval_one,eval_ofNat,eval_comp,budget,cap,entryCap,hp]

def loop := Iterate.routine body.code budget budget_poly
def invert := prepare.seq loop

variable (D : Shape n) (x : Fin n → ℚ)
theorem loop_ok (hl : Lower D) (hd : IsUnit D.det) :
    loop.Emits (tape n 0 D x 0) (system D⁻¹ x) := by
  let l := (tape n 0 D x 0).length
  have hs : rational_linear_system_encoding_size D x ≤ l := by
    apply (size_bounds D x).1.trans
    simp only [l,tape,packet,List.length_append,SystemFrames.frame_length]
    omega
  have hn : n ≤ l := (vector_size_ge x).trans ((Nat.le_add_left _ _).trans hs)
  have h := run_path D x hl hd hs n 0 rfl
  have hb := tape_bound D x hd hs 0 n (Nat.zero_add _)
  rw [start_rows,end_rows] at h
  rw [end_rows] at hb
  obtain ⟨k,he,hk⟩ := RowLoop.price (done D x D⁻¹ n) hb
  obtain ⟨t,ht,hc⟩ := h (.last he)
  apply Iterate.emits body.code budget_poly ht
  rw [budget,add_mul,one_mul]
  exact hc.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) hk)

theorem invert_ok (hl : Lower D) (hd : IsUnit D.det) :
    invert.Emits (system D x) (system D⁻¹ x) :=
  chain (prepare_ok D x) (loop_ok D x hl hd)

end FlatnessBits.Forward
