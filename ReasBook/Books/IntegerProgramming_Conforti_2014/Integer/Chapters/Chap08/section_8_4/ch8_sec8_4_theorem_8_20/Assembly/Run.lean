/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Cost

namespace CuttingStockProblem.Cells820.Assembly
open Combined Polynomial
variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- The list produced by build is the actual input of the binary search.
The last three fields meter list construction, search packets and writing. -/
def run : Option (List Bool × Windows.Bill × Control.Bill × ℕ × ℕ × ℕ) := do
  let (L,b) ← Windows.generate p (bank (Windows.slot m))
  let l := build (List.ofFn p.demand) L
  let (some t,s,k) ← Packed.enact p (Control.deck bank) l.out | none
  let w := Writeback.writeTable p t
  return (w.out,b,s,l.steps,k,w.steps)

def expense (b : Windows.Bill) (s : Control.Bill) (g k w : ℕ) :=
  g + Packed.accounted b s k w

noncomputable def estimate : Polynomial ℕ :=
  C (64*((m+2)*2^m)) * countPoly m + Packed.accountedBound bank

theorem run_spec (ok : Certified bank) :
    ∃ bits b s g k w t, run p bank = some (bits,b,s,g,k,w) ∧
      Packed.deliver p bank = some (bits,b,s,k,w) ∧
      Writeback.Written p t bits w ∧
      volume g k w b.calls s.solver.calls ≤ (p.fieldBits+1)^(2^(4*m+6)) ∧
      expense b s g k w ≤ (estimate bank).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨t,b,s,_,hr,L,h⟩ := schedule_spec p bank ok
  obtain ⟨k,hk,hb⟩ := Packed.enact_spec p (Control.deck bank) (Transfer.jobs p L)
    (fun _ hj => Transfer.fits p L hj) h.scheduled
  have hw := Writeback.writeTable_spec p h.optimal (run_length p bank hr)
  obtain ⟨L',b',he,_,hlen,_,_,hm⟩ := Windows.generate_spec p _ (ok (Windows.slot m))
  rw [h.generated] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
  have hg := build_bound p L hlen
  have hc := (Windows.measured_le p _ _ hm).1
  refine ⟨_,b,s,(build (List.ofFn p.demand) L).steps,k,_,t,?_,?_,hw,
    volume_bound p hg hb hw.step_le hc h.calls,?_,h.exactSupply,h.optimal⟩
  · simp [run,h.generated,build_eq,hk]
  · simp [Packed.deliver,h.generated,hk]
  · rw [estimate,eval_add,eval_mul,eval_C,poly_count,Packed.accountedBound,
      eval_add,eval_add,eval_mul,poly_count]
    exact Nat.add_le_add hg (Nat.add_le_add (Nat.add_le_add h.cost
      (hb.trans (Nat.mul_le_mul h.calls (Packed.unit_bound p _ _))))
      (hw.step_le.trans (Packed.unit_bound p _ _)))

theorem fixed (m : ℕ) :
    ∃ (e : Bank m) (P : Polynomial ℕ), Certified e ∧ ∀ q : CuttingStockProblem m,
      ∃ bits b s g k w t, run q e = some (bits,b,s,g,k,w) ∧
        Fast820.unpack q bits = some t ∧
        volume g k w b.calls s.solver.calls ≤ (q.fieldBits+1)^(2^(4*m+6)) ∧
        expense b s g k w ≤ P.eval q.fieldBits ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand := by
  obtain ⟨e,h⟩ := bank_exists m
  refine ⟨e,estimate e,h,fun q => ?_⟩
  obtain ⟨bits,b,s,g,k,w,t,hr,_,hw,rest⟩ := run_spec q e h
  exact ⟨bits,b,s,g,k,w,t,hr,hw.unpack,rest⟩

/-- Even the uniformly bounded part already violates the product deadline. -/
theorem volume_not_product :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1, ∃ e : Bank 1, ∃ bits b s g k w,
      Certified e ∧ run q e = some (bits,b,s,g,k,w) ∧
      volume g k w b.calls s.solver.calls ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  let n := C * 2^c + 1
  obtain ⟨e,_,_,_,_,_,_,ok,hr,hv⟩ := h (Review.wide n)
  obtain ⟨bits,b,s,g,k,w,_,hs,hd,_⟩ := run_spec _ e ok
  rw [hr] at hs
  simp only [Option.some.injEq,Prod.mk.injEq] at hs
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := hs
  obtain ⟨_,_,_,_,_,_,_,hd',hu,_⟩ := Packed.deliver_spec (Review.wide n) e ok
  rw [hd] at hd'
  simp only [Option.some.injEq,Prod.mk.injEq] at hd'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hd'
  obtain ⟨_,_,_,_,_,_,hu',hz,_⟩ := stream_spec (Review.wide n) e ok
  rw [hu] at hu'
  simp only [Option.some.injEq,Prod.mk.injEq] at hu'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hu'
  have hl := (window_exceeds C c n le_rfl e ok hz).1
  exact hl.not_ge (le_trans (by unfold volume; omega) hv)

end CuttingStockProblem.Cells820.Assembly
