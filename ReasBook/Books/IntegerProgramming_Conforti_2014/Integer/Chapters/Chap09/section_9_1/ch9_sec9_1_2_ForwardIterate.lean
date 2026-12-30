/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ForwardSpace

namespace FlatnessBits.Forward.Elim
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
attribute [local irreducible] tick prepareOne

def allowance (l : ℕ) := (l+1)*tick.fuel (cap (pad l))
theorem allowance_poly : ∃ p : Polynomial ℕ, ∀ l, p.eval l = allowance l := by
  obtain ⟨p,hp⟩ := tick.polynomial
  refine ⟨(X + 1) * p.comp (cap (pad X)),?_⟩
  intro l
  simp only [eval_mul,eval_add,eval_X,eval_one,eval_ofNat,eval_comp,allowance,cap,pad,entryCap,hp]

def gauss := Iterate.routine tick.code allowance allowance_poly
def eliminate := prepareOne.seq gauss

variable (B : Shape n) (x : Fin n → ℚ)
theorem path {l : ℕ} (hu : ∀ k, IsUnit (panel B k).det)
    (hs : rational_linear_system_encoding_size B x ≤ l)
    (j k : ℕ) (hk : j + k = n) :
    RowLoop.Path tick (cap (pad l)) j (tape j k B x (panel B k)⁻¹)
      (tape 0 n B x (panel B n)⁻¹) := by
  induction j generalizing k with
  | zero =>
    rw [show k = n by omega]
    exact RowLoop.zero _ _ _
  | succ j ih =>
    let r : Fin n := ⟨k,by omega⟩
    have h := tick_ok B x (panel B r.val)⁻¹ r j
    rw [pivot_next B _ r (Matrix.mul_nonsing_inv _ (hu _)) (hu _)] at h
    have hm := RowLoop.one h (state_bits B x hs (j+1) k hk (hu k))
    simpa only [Nat.add_comm 1 j] using RowLoop.join hm (ih (k+1) (by omega))

theorem eliminate_ok (hu : ∀ k, IsUnit (panel B k).det) :
    eliminate.Emits (system B x) (system B⁻¹ x) := by
  refine chain (prepareOne_ok B x) ?_
  let l := (tape n 0 B x 1).length
  have hs : rational_linear_system_encoding_size B x ≤ l := by
    apply (size_bounds B x).1.trans
    simp only [l,tape,packet,List.length_append,SystemFrames.frame_length]
    omega
  have hn : n ≤ l := (vector_size_ge x).trans ((Nat.le_add_left _ _).trans hs)
  have h := path B x hu hs n 0 rfl
  have hb := state_bits B x hs 0 n (Nat.zero_add _) (hu n)
  rw [panel_zero,inv_one,panel_full] at h
  rw [panel_full] at hb
  obtain ⟨k,he,hk⟩ := RowLoop.price (stop_ok B x B⁻¹ n) hb
  obtain ⟨t,ht,hc⟩ := h (.last he)
  apply Iterate.emits tick.code allowance_poly ht
  rw [allowance,add_mul,one_mul]
  exact hc.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hn) hk)

end FlatnessBits.Forward.Elim
