/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxControl.Collect

namespace CuttingStockProblem.Cells820.BoxControl
open Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) {α : Type}

theorem clock_sum (e : Kernel) (as : List (Windows.Window p)) :
    (as.map (clock p e)).sum ≤ as.length*(clockPoly m e).eval p.fieldBits := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (eval _ _)]
    exact Nat.add_le_add (clock_spec p e a).2 ih

/-- Per visited window, including at most one cons of a returned row. -/
noncomputable def unitCost (m : ℕ) (e : Kernel) :=
  C 11 + Windows.requestPoly m + clockPoly m e

noncomputable def localPoly (m : ℕ) (e : Kernel) :=
  Windows.labelsPoly m * unitCost m e + C (m+5)

/-- Only use the second term of this polynomial when adding control to
an upstream cost already containing sent + received + instructions. -/
noncomputable def combinedPoly (m : ℕ) (e : Kernel) :=
  Windows.billPoly m e + localPoly m e

lemma shape (e : Kernel) (he : e.certified (m+1)) (as : List (Windows.Window p))
    {L : p.Plan} {b : Windows.Bill} (h : Windows.collect p e as = some (L,b)) :
    L.length ≤ as.length ∧ b.calls = as.length ∧
    b.sent ≤ as.length * Windows.wireBound m p.fieldBits := by
  induction as generalizing L b with
  | nil =>
    simp [Windows.collect] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons a as ih =>
    obtain ⟨s,w,hq,_,hn,hs,_⟩ := Windows.query_spec p a e he
    have hw := hs.trans_le (Windows.payload_length p a)
    cases ht : Windows.collect p e as with
    | none => simp [Windows.collect,hq,ht] at h
    | some r =>
      obtain ⟨l,c⟩ := r
      obtain ⟨hl,hc,hb⟩ := ih ht
      simp [Windows.collect,hq,ht] at h
      obtain ⟨rfl,rfl⟩ := h
      cases s <;> simp [Windows.Bill.plus,Nat.succ_mul as.length] <;> omega

theorem steps_le (e : Kernel) (he : e.certified (m+1)) (as : List (Windows.Window p))
    {L : p.Plan} {b : Windows.Bill} (h : Windows.collect p e as = some (L,b)) :
    steps p e as L b ≤ as.length*(unitCost m e).eval p.fieldBits + (m+5) := by
  obtain ⟨hl,_,hs⟩ := shape p e he as h
  have hc := clock_sum p e as
  rw [steps,walkSteps,unitCost,eval_add,eval_add,eval_C,Windows.eval_request,
    Nat.mul_add as.length,Nat.mul_add as.length]
  omega

theorem local_bound (e : Kernel) (he : e.certified (m+1)) {L : p.Plan} {b : Windows.Bill}
    (h : Windows.generate p e = some (L,b)) :
    steps p e (Windows.windows p) L b ≤ (localPoly m e).eval p.fieldBits := by
  rw [localPoly,eval_add,eval_mul,eval_C,Windows.eval_labels]
  exact (steps_le p e he _ h).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Windows.windows_bound p)) _)

theorem lift_run (u : Ports p α) (bank : Bank m) (as : List (Windows.Window p))
    (hu : ∀ a ∈ as, Agrees p u (bank (Windows.slot m)) a)
    {L : p.Plan} {b : Windows.Bill} (h : Windows.collect p (bank (Windows.slot m)) as = some (L,b)) :
    ∃ r, run p u (Control.deck bank) as = some (L,r) ∧ r.wire = b ∧
      r.steps = steps p (bank (Windows.slot m)) as L b := by
  have H := run_eq p u bank as hu
  rw [h] at H
  cases hr : run p u (Control.deck bank) as with
  | none => simp [hr] at H
  | some z =>
    obtain ⟨t,r⟩ := z
    simp only [hr,Option.map_some,visible,Option.some.injEq,Prod.mk.injEq] at H
    obtain ⟨rfl,hb,hs⟩ := H
    exact ⟨r,rfl,hb,hs⟩

def volume (r : Meter α) := r.wire.sent+r.wire.received+r.wire.instructions+r.steps

theorem generate_spec (bank : Bank m) (ok : Certified bank) (u : Ports p α)
    (hu : ∀ a ∈ Windows.windows p, Agrees p u (bank (Windows.slot m)) a) :
    ∃ L r, run p u (Control.deck bank) (Windows.windows p) = some (L,r) ∧
      Windows.generate p (bank (Windows.slot m)) = some (L,r.wire) ∧
      Windows.Covers p L ∧ L.length ≤ Windows.limit m p.fieldBits ∧
      (L.map (label p)).Nodup ∧ (∀ s : p.Roll, ∃ t ∈ L, label p t = label p s) ∧
      r.wire.calls = (Windows.windows p).length ∧
      r.wire.sent = ((Windows.windows p).map (fun a => (Windows.payload p a).length)).sum ∧
      r.wire.received = r.wire.calls + (L.map (Windows.pointSize p)).sum ∧
      r.wire.received+r.wire.calls ≤ r.wire.instructions ∧
      r.steps = steps p (bank (Windows.slot m)) (Windows.windows p) L r.wire ∧
      r.steps ≤ (localPoly m (bank (Windows.slot m))).eval p.fieldBits ∧
      volume r ≤ (combinedPoly m (bank (Windows.slot m))).eval p.fieldBits := by
  have he : (bank (Windows.slot m)).certified (m+1) := ok _
  obtain ⟨L,b,h,hc,hl,hn,ha,hm⟩ := Windows.generate_spec p _ he
  obtain ⟨r,hr,hb,hs⟩ := lift_run p u bank _ hu h
  subst b
  obtain ⟨ht,hv,_⟩ := Windows.wire_exact p _ he h
  have hw := hs.trans_le (local_bound p _ he h)
  refine ⟨L,r,hr,h,hc,hl,hn,ha,hm.1.trans (Windows.windows_length p).symm,ht,hv,by rw [hm.1]; exact hm.2.2.1,
    hs,hw,?_⟩
  rw [combinedPoly,eval_add]
  exact Nat.add_le_add (Windows.measured_le p _ _ hm).2.2.2 hw

theorem fixed_control (m : ℕ) :
    ∃ (bank : Bank m) (P : Polynomial ℕ), Certified bank ∧
    ∀ q : CuttingStockProblem m, ∃ L r,
      run q (original q) (Control.deck bank) (Windows.windows q) = some (L,r) ∧
      Windows.generate q (bank (Windows.slot m)) = some (L,r.wire) ∧
      Windows.Covers q L ∧ L.length ≤ Windows.limit m q.fieldBits ∧
      r.wire.calls = (Windows.windows q).length ∧ volume r ≤ P.eval q.fieldBits := by
  obtain ⟨e,ok⟩ := bank_exists m
  refine ⟨e,combinedPoly m (e (Windows.slot m)),ok,fun q => ?_⟩
  obtain ⟨L,r,h,hg,hc,hl,_,_,hn,_,_,_,_,_,hw⟩ :=
    generate_spec q e ok (original q) (fun _ _ => original_agrees q _ _)
  exact ⟨L,r,h,hg,hc,hl,hn,hw⟩

end CuttingStockProblem.Cells820.BoxControl
