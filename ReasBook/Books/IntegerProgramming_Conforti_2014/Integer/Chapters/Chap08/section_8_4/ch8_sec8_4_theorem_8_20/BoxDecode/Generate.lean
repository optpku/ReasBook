/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxDecode.Query

namespace CuttingStockProblem.Cells820.BoxDecode
open BitRun FlatnessBits

/-- Fold over preassembled requests, accumulating only the decoding
steps beside the original solver bill. List control is a separate cost. -/
def collect (widths : Vec) (e : Kernel) :
    List Word → Option (List Vec × Windows.Bill × ℕ)
  | [] => some ([],⟨0,0,0,0⟩,0)
  | r::rs => do
    let (u,b,k) ← query widths e r
    let (t,c,l) ← collect widths e rs
    return (u.toList ++ t,b.plus c,k+l)

/-- A formula for the sum of the actual steps, not a loop counter
computed on the data path. -/
def charge (m : ℕ) (b : Windows.Bill) (n : ℕ) := b.received + n*(2*m+4)

variable {m : ℕ} (p : CuttingStockProblem m) (e : Kernel)

def generate :=
  collect (ws p) e ((Windows.windows p).map (Windows.payload p))

lemma collect_eq (he : e.certified (m+1)) (widths : Vec) (hw : widths.length = m)
    (as : List (Windows.Window p)) {L : p.Plan} {b : Windows.Bill}
    (h : Windows.collect p e as = some (L,b)) :
    collect widths e (as.map (Windows.payload p)) =
      some (L.map (row p),b,charge m b L.length) ∧
    charge m b L.length ≤ as.length * perCall m p.fieldBits ∧ L.length ≤ b.calls := by
  induction as generalizing L b with
  | nil =>
    simp [Windows.collect] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [collect,charge]
  | cons a as ih =>
    obtain ⟨u,c,hq,_,hq',hu⟩ := query_spec p e a he widths hw
    have hc : c.calls = 1 := by
      obtain ⟨u',c',hq'',_,hc',_⟩ := Windows.query_spec p a e he
      exact (Prod.mk.inj (Option.some.inj (hq.symm.trans hq''))).2.symm ▸ hc'
    cases ht : Windows.collect p e as with
    | none => simp [Windows.collect,hq,ht] at h
    | some t =>
      obtain ⟨l,d⟩ := t
      obtain ⟨ht',hl,hd⟩ := ih ht
      simp [Windows.collect,hq,ht] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨?_,?_,?_⟩
      · cases u <;> simp [collect,hq',ht',charge,Windows.Bill.plus,Nat.succ_mul] <;> omega
      · unfold charge at hl ⊢
        simp only [Windows.Bill.plus,List.length_append,List.length_cons,
          Nat.add_mul,Nat.succ_mul as.length]
        omega
      · cases u <;> simp [Windows.Bill.plus,hc] <;> omega

private lemma block_min (xs : List ℕ) : 2*xs.length ≤ (Writeback.block xs).length := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    rw [show Writeback.block (n::xs) = Writeback.packet n ++ Writeback.block xs from rfl]
    simp only [Writeback.packet,integer,List.length_append,List.length_cons,natural_length]
    omega

lemma point_min (L : p.Plan) :
    L.length * (2*m+2) ≤ (L.map (Windows.pointSize p)).sum := by
  induction L with
  | nil => simp
  | cons s l ih =>
    have hs : 2*m+2 ≤ Windows.pointSize p s := by
      rw [Windows.pointSize,point_block]
      apply le_trans _ (block_min _)
      simp only [List.length_cons,List.length_ofFn]
      omega
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- In particular the local work is bounded by the volume of the actual
replies, with no dependence on a choice of polynomial for the solver. -/
theorem generate_eq (he : e.certified (m+1)) {L : p.Plan} {b : Windows.Bill}
    (h : Windows.generate p e = some (L,b)) :
    generate p e = some (L.map (row p),b,charge m b L.length) ∧
    charge m b L.length ≤ b.calls * perCall m p.fieldBits ∧
    charge m b L.length ≤ 2*b.received + b.calls := by
  obtain ⟨heq,hb,hl⟩ := collect_eq p e he (ws p) List.length_ofFn _ h
  obtain ⟨_,_,hg,_,_,_,_,hm⟩ := Windows.generate_spec p e he
  rw [h] at hg
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  refine ⟨heq,by rwa [hm.1,← Windows.windows_length],?_⟩
  have hv := (Windows.wire_exact p e he h).2.1
  have hmin := point_min p L
  unfold charge
  rw [show 2*m+4=2*m+2+2 by omega,Nat.mul_add]
  omega

/-- Bit rows already have the pattern format used in the search stage. -/
lemma source_rows (L : p.Plan) (k B : ℕ) :
    L.map (row p) = (Packing.source p (L,k) B).patterns := rfl

open Polynomial

noncomputable def estimate (m : ℕ) : Polynomial ℕ :=
  Windows.labelsPoly m * (C 1 + C (m+1) * (C 2 * X + C 2) + C (2*m+4))

lemma eval_estimate (m w : ℕ) :
    (estimate m).eval w = Windows.limit m w * perCall m w := by
  simp only [estimate,eval_mul,Windows.eval_labels,eval_add,eval_X,eval_C,perCall]

theorem generate_spec (he : e.certified (m+1)) :
    ∃ L b, Windows.generate p e = some (L,b) ∧
      generate p e = some (L.map (row p),b,charge m b L.length) ∧
      Windows.Covers p L ∧ L.length ≤ Windows.limit m p.fieldBits ∧
      (L.map (label p)).Nodup ∧ (∀ s : p.Roll, ∃ t ∈ L, label p t = label p s) ∧
      Windows.Measured p e b ((Windows.active p).length^(m+1)) ∧
      charge m b L.length ≤ 2*b.received + b.calls ∧
      charge m b L.length ≤ (estimate m).eval p.fieldBits := by
  obtain ⟨L,b,h,hc,hl,hd,ha,hm⟩ := Windows.generate_spec p e he
  obtain ⟨heq,hb,hv⟩ := generate_eq p e he h
  refine ⟨L,b,h,heq,hc,hl,hd,ha,hm,hv,?_⟩
  rw [eval_estimate]
  exact hb.trans (Nat.mul_le_mul_right _ (Windows.measured_le p e b hm).1)

end CuttingStockProblem.Cells820.BoxDecode
