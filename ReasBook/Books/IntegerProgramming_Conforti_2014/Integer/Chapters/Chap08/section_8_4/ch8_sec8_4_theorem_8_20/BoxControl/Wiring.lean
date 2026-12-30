/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxControl.Bound

namespace CuttingStockProblem.Cells820.BoxControl
open FlatnessBits Polynomial
variable {m : ℕ} (p : CuttingStockProblem m)

/-- Plug in two metered stages without running the unmetered sender
or parser. The decoder receives the response of this same kernel call. -/
def connect (pack : Windows.Window p → Bits × ℕ)
    (read : Windows.Window p → Bits → Option (Option p.Roll) × ℕ) : Ports p ℕ :=
  ⟨pack,read,0,Nat.add⟩

/-- Contracts on the supplied windows only. There is no requirement
on the decoder cost or result for responses not made by the solver. -/
def Charges (u : Ports p ℕ) (e : Kernel) (a : Windows.Window p) (K D : ℕ) :=
  Agrees p u e a ∧ (u.send a).2 ≤ K ∧
  ∀ out k, FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) = some (out,k) → (u.read a out).2 ≤ D

/-- Proof-only notation for the answer-side counter evaluated on the
original response. Indexed by a window occurrence, not just a label. -/
def replySteps (u : Ports p ℕ) (e : Kernel) (a : Windows.Window p) :=
  match FlatnessBits.run e.code (Windows.payload p a) (e.fuel (Windows.payload p a).length) with
  | some (out,_) => (u.read a out).2
  | none => 0

theorem invoke_extra (u : Ports p ℕ) (e : Kernel) (a : Windows.Window p)
    (K D : ℕ) (h : Charges p u e a K D) {s : Option p.Roll} {b : Meter ℕ}
    (hi : invoke p u e a = some (s,b)) :
    b.packet = (u.send a).2 ∧ b.reply = replySteps p u e a ∧
    b.packet ≤ K ∧ b.reply ≤ D := by
  unfold invoke at hi
  simp only [h.1.1,Control.count_eq,(clock_spec p e a).1] at hi
  cases hr : FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) with
  | none => simp [hr] at hi
  | some v =>
    obtain ⟨out,k⟩ := v
    cases hs : (u.read a out).1 with
    | none => simp [hr,hs] at hi
    | some t =>
      simp [hr,hs] at hi
      obtain ⟨rfl,rfl⟩ := hi
      exact ⟨rfl,by simp [replySteps,hr],h.2.1,h.2.2 out k hr⟩

theorem gather_extra (u : Ports p ℕ) (e : Kernel) (as : List (Windows.Window p))
    (K D : ℕ) (h₀ : u.empty = 0) (hadd : u.join = (· + ·))
    (h : ∀ a ∈ as, Charges p u e a K D) {L : p.Plan} {r : Meter ℕ}
    (hr : gather p u e as = some (L,r)) :
    r.packet = (as.map fun a => (u.send a).2).sum ∧
    r.reply = (as.map (replySteps p u e)).sum ∧
    r.packet ≤ as.length*K ∧ r.reply ≤ as.length*D := by
  induction as generalizing L r with
  | nil =>
    simp [gather] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp [h₀]
  | cons a as ih =>
    cases hi : invoke p u e a with
    | none => simp [gather,hi] at hr
    | some v =>
      obtain ⟨s,b⟩ := v
      obtain ⟨hp,hq,hk,hd⟩ := invoke_extra p u e a K D (h a List.mem_cons_self) hi
      cases ht : gather p u e as with
      | none => simp [gather,hi,ht] at hr
      | some w =>
        obtain ⟨t,c⟩ := w
        obtain ⟨hp',hq',hk',hd'⟩ := ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)) ht
        cases s <;> simp [gather,hi,ht] at hr <;> obtain ⟨rfl,rfl⟩ := hr <;>
          simp only [combine,hadd,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] <;>
          omega

theorem run_extra (u : Ports p ℕ) (bank : Bank m) (as : List (Windows.Window p))
    (K D : ℕ) (h₀ : u.empty = 0) (hadd : u.join = (· + ·))
    (h : ∀ a ∈ as, Charges p u (bank (Windows.slot m)) a K D) {L : p.Plan} {r : Meter ℕ}
    (hr : run p u (Control.deck bank) as = some (L,r)) :
    r.packet = (as.map fun a => (u.send a).2).sum ∧
    r.reply = (as.map (replySteps p u (bank (Windows.slot m)))).sum ∧
    r.packet ≤ as.length*K ∧ r.reply ≤ as.length*D := by
  rw [run,select_eq] at hr
  cases ht : gather p u (bank (Windows.slot m)) as with
  | none => simp [ht] at hr
  | some w =>
    obtain ⟨t,c⟩ := w
    simp [ht] at hr
    obtain ⟨rfl,rfl⟩ := hr
    have hf := gather_extra p u _ as K D h₀ hadd h ht
    exact hf

/-- When packet and reply steps include the transfers, wire lengths
are telemetry. Do not add them again. -/
def charged (r : Meter ℕ) := r.steps + r.wire.instructions + r.packet + r.reply

theorem connected (bank : Bank m) (ok : Certified bank) (u : Ports p ℕ)
    (K D : ℕ) (h₀ : u.empty = 0) (hadd : u.join = (· + ·))
    (h : ∀ a ∈ Windows.windows p, Charges p u (bank (Windows.slot m)) a K D) :
    ∃ L r, run p u (Control.deck bank) (Windows.windows p) = some (L,r) ∧
      Windows.generate p (bank (Windows.slot m)) = some (L,r.wire) ∧
      Windows.Covers p L ∧ L.length ≤ Windows.limit m p.fieldBits ∧
      r.wire.calls = (Windows.windows p).length ∧
      r.steps ≤ (localPoly m (bank (Windows.slot m))).eval p.fieldBits ∧
      r.packet ≤ r.wire.calls*K ∧ r.reply ≤ r.wire.calls*D ∧
      charged r ≤ (combinedPoly m (bank (Windows.slot m))).eval p.fieldBits +
        Windows.limit m p.fieldBits*(K+D) := by
  obtain ⟨L,r,hr,hg,hc,hl,_,_,hn,_,_,_,_,hs,hv⟩ :=
    generate_spec p bank ok u (fun _ ha => (h _ ha).1)
  obtain ⟨_,_,hk,hd⟩ := run_extra p u bank _ K D h₀ hadd h hr
  refine ⟨L,r,hr,hg,hc,hl,hn,hs,by rw [hn]; exact hk,by rw [hn]; exact hd,?_⟩
  have hb := Nat.mul_le_mul_right (K+D) (Windows.windows_bound p)
  rw [Nat.mul_add (Windows.windows p).length] at hb
  unfold charged
  unfold volume at hv
  omega

end CuttingStockProblem.Cells820.BoxControl
