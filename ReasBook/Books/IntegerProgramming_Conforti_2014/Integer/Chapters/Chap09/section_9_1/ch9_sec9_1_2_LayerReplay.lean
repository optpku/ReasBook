/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSource
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PointCharge
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PackedPoint

/-! Bound the actual point replay by the size of the original system
and direction. The user of the queue need not supply any estimate on
the residual point or on the suffix of its path packet. -/
namespace FlatnessBits.LayerReplay
open LiftPath LayerSource BranchTape BranchSearch Polynomial
open FrontierFinish (amount region)
variable {k n m : ℕ}

theorem member (rs : Queue k) (r : Residual k) (hr : r ∈ rs) :
    r.costSize ≤ amount rs := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    rw [amount]
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.le_add_right _ _
    · exact (ih hr).trans (Nat.le_add_left _ _)

def executed (r : Residual k) (x : Fin r.s.n → ℤ) (z : Fin k → ℤ) (v : ℕ) :=
  ∀ raw : Retained.Raw r,
    PackedPoint.solve r raw (vector x) (PackedPoint.legal r x) =
      (TapeReplay.encode (some z),v)

theorem measured (k : ℕ) : ∃ p : Polynomial ℕ, ∀ (r : Residual k),
    r.ready → ∀ x ∈ points r.s.A r.s.b, ∃ v,
      executed r x (r.path.apply x) v ∧
      (TapeReplay.encode (some (r.path.apply x))).length < v ∧
      v + EncodingSize.integerVector (r.path.apply x) + (vector x).length ≤ p.eval r.costSize := by
  obtain ⟨q,hq⟩ := PointCharge.local_cost k
  refine ⟨(PackedPoint.limit k).comp (X+2*q) + 2*q,?_⟩
  intro r hr x hx
  let raw : Retained.Raw r := ⟨_,[],rfl⟩
  obtain ⟨w,_,_,hb⟩ := hq r hr ⟨x,hx⟩
  have hl : (vector x).length ≤ 2*q.eval r.costSize := by
    rw [RestoreSize.vector_bits]
    change _ + EncodingSize.integerVector x ≤ _ at hb
    omega
  obtain ⟨v,hv,hs,hu⟩ := PackedPoint.certified r raw x (PackedPoint.legal r x)
  refine ⟨v,fun a ↦ ?_,hs,?_⟩
  · rw [PackedPoint.independence r a raw]
    exact hv
  · simp only [eval_add,eval_comp,eval_X,eval_mul,eval_ofNat]
    exact Nat.add_le_add (hu.trans (evalMono _ (Nat.add_le_add_left hl _))) hl

def restored (rs : Queue k) (w bound : ℕ) (z : Fin k → ℤ) (q : Source rs) :=
  replay rs z q ∧ ∃ v, executed (rs.get q.1) q.2 z v ∧
    (TapeReplay.encode (some z)).length < v ∧
    w + v + EncodingSize.integerVector z + (vector q.2).length ≤ bound

theorem from_queue (k : ℕ) : ∃ p : Polynomial ℕ, (∀ s, s ≤ p.eval s) ∧ ∀ (rs : Queue k),
    (∀ r ∈ rs, r.ready) → ∀ w s, w + amount rs ≤ s →
    ∀ z q, restored rs w (p.eval s) z q ↔ emits rs z q := by
  obtain ⟨f,hf⟩ := measured k
  refine ⟨X+f,fun s ↦ ?_,?_⟩
  · rw [eval_add,eval_X]; exact Nat.le_add_right _ _
  intro rs hr w s h z q
  rw [restored,replay_iff]
  refine ⟨And.left,fun e ↦ ⟨e,?_⟩⟩
  let r := rs.get q.1
  have hm : r ∈ rs := rs.get_mem q.1
  obtain ⟨v,hv,hl,hb⟩ := hf r (hr _ hm) q.2 e.1
  have hs : r.costSize ≤ s := (member rs r hm).trans ((Nat.le_add_left _ _).trans h)
  have he : r.path.apply q.2 = z := e.2
  rw [← he]
  refine ⟨v,hv,hl,?_⟩
  rw [eval_add,eval_X]
  have := hb.trans (evalMono f hs)
  omega

end FlatnessBits.LayerReplay
