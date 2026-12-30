/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxControl.Wiring
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Run

namespace CuttingStockProblem.Cells820.BoxControl
open Combined Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m) {α : Type}

/-- Adapter for the already metered Assembly suffix. The windows
argument denotes an existing linked list, shared with the controller. -/
def pipeline (u : Ports p α) (d : Control.Deck) (as : List (Windows.Window p)) :
    Option (List Bool × Meter α × Control.Bill × ℕ × ℕ × ℕ) := do
  let (L,r) ← run p u d as
  let l := Assembly.build (List.ofFn p.demand) L
  let (some t,s,k) ← Packed.enact p d l.out | none
  let w := Writeback.writeTable p t
  return (w.out,r,s,l.steps,k,w.steps)

theorem splice (u : Ports p α) {L : p.Plan} {r : Meter α}
    (hr : run p u (Control.deck bank) (Windows.windows p) = some (L,r))
    (hg : Windows.generate p (bank (Windows.slot m)) = some (L,r.wire))
    {bits : List Bool} {b : Windows.Bill} {s : Control.Bill} {g k w : ℕ}
    (ha : Assembly.run p bank = some (bits,b,s,g,k,w)) :
    pipeline p u (Control.deck bank) (Windows.windows p) = some (bits,r,s,g,k,w) ∧
    b = r.wire := by
  cases he : Packed.enact p (Control.deck bank) (Assembly.build (List.ofFn p.demand) L).out with
  | none => simp [Assembly.run,hg,he] at ha
  | some v =>
    obtain ⟨(_|t),s',k'⟩ := v
    · simp [Assembly.run,hg,he] at ha
    · simp [Assembly.run,hg,he] at ha
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ha
      exact ⟨by simp [pipeline,hr,he],rfl⟩

/-- For the existing (wire-counting) cost, add just the new local steps. -/
def expense (r : Meter α) (s : Control.Bill) (g k w : ℕ) :=
  Assembly.expense r.wire s g k w + r.steps

noncomputable def estimate :=
  Assembly.estimate bank + localPoly m (bank (Windows.slot m))

theorem pipeline_spec (ok : Certified bank) (u : Ports p α)
    (hu : ∀ a ∈ Windows.windows p, Agrees p u (bank (Windows.slot m)) a) :
    ∃ bits r s g k w t L,
      pipeline p u (Control.deck bank) (Windows.windows p) = some (bits,r,s,g,k,w) ∧
      Assembly.run p bank = some (bits,r.wire,s,g,k,w) ∧
      run p u (Control.deck bank) (Windows.windows p) = some (L,r) ∧
      Windows.generate p (bank (Windows.slot m)) = some (L,r.wire) ∧
      r.wire.calls = (Windows.windows p).length ∧
      Writeback.Written p t bits w ∧
      expense r s g k w ≤ (estimate bank).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨L,r,hr,hg,_,_,_,_,hn,_,_,_,_,hs,_⟩ := generate_spec p bank ok u hu
  obtain ⟨bits,b,s,g,k,w,t,ha,_,hw,_,he,hopt⟩ := Assembly.run_spec p bank ok
  obtain ⟨hp,rfl⟩ := splice p bank u hr hg ha
  refine ⟨bits,r,s,g,k,w,t,L,hp,ha,hr,hg,hn,hw,?_,hopt⟩
  rw [estimate,eval_add]
  exact Nat.add_le_add he hs

theorem fixed_pipeline (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ bits r s g k w t,
        pipeline q (original q) (Control.deck e) (Windows.windows q) = some (bits,r,s,g,k,w) ∧
        Assembly.run q e = some (bits,r.wire,s,g,k,w) ∧ Fast820.unpack q bits = some t ∧
        expense r s g k w ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,h⟩ := bank_exists m
  refine ⟨e,estimate e,h,fun q => ?_⟩
  obtain ⟨bits,r,s,g,k,w,t,_,hp,ha,_,_,_,hw,hrest⟩ :=
    pipeline_spec q e h (original q) (fun _ _ => original_agrees q _ _)
  exact ⟨bits,r,s,g,k,w,t,hp,ha,hw.unpack,hrest⟩

/-- Accounting for metered ports that include both directions of
transfer. Counts are added once. No subtraction with truncation. -/
def metered (r : Meter ℕ) (s : Control.Bill) (g k w : ℕ) :=
  g + charged r + (s.localSteps+s.solver.instructions) + k + w

theorem replace_wire (r : Meter ℕ) (s : Control.Bill) (g k w : ℕ) :
    metered r s g k w + r.wire.sent + r.wire.received =
    expense r s g k w + r.packet + r.reply := by
  unfold metered charged expense Assembly.expense Packed.accounted scheduledCost
  omega

noncomputable def meteredBound (K D : Polynomial ℕ) :=
  estimate bank + Windows.labelsPoly m * (K+D)

/-- Conditional composition lemma, separate from the unconditional
controller bound. K and D are per-window packet and decoding bounds. -/
theorem metered_spec (ok : Certified bank) (u : Ports p ℕ)
    (K D : Polynomial ℕ) (h₀ : u.empty = 0) (hadd : u.join = (· + ·))
    (h : ∀ a ∈ Windows.windows p, Charges p u (bank (Windows.slot m)) a
      (K.eval p.fieldBits) (D.eval p.fieldBits)) :
    ∃ bits r s g k w t,
      pipeline p u (Control.deck bank) (Windows.windows p) = some (bits,r,s,g,k,w) ∧
      Assembly.run p bank = some (bits,r.wire,s,g,k,w) ∧ Fast820.unpack p bits = some t ∧
      metered r s g k w ≤ (meteredBound bank K D).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨bits,r,s,g,k,w,t,_,hp,ha,hr,_,_,hw,hc,ho⟩ :=
    pipeline_spec p bank ok u (fun _ ha => (h _ ha).1)
  obtain ⟨_,_,hk,hd⟩ := run_extra p u bank _ _ _ h₀ hadd h hr
  refine ⟨bits,r,s,g,k,w,t,hp,ha,hw.unpack,?_,ho⟩
  rw [meteredBound,eval_add,eval_mul,eval_add,Windows.eval_labels]
  have hb := Nat.mul_le_mul_right (K.eval p.fieldBits + D.eval p.fieldBits) (Windows.windows_bound p)
  rw [Nat.mul_add (Windows.windows p).length] at hb
  have := replace_wire r s g k w
  omega

end CuttingStockProblem.Cells820.BoxControl
