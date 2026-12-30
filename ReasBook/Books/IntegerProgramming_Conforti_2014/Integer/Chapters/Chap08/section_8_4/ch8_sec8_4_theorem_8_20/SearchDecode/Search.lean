/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.SearchDecode.Run

namespace CuttingStockProblem.Cells820.SearchDecode
open Combined

variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

/-- No coverage hypothesis on L. Even an arbitrary list for which the
last probe fails returns exactly the same status and control statistics.
The estimate includes all preceding attempts. -/
theorem all_jobs (ok : Certified bank) (L : p.Plan) :
    ∃ a s k r, enact p bank (Transfer.jobs p L) = some (a.map (render p),s,k,r) ∧
      Packed.enact p (Control.deck bank) (Transfer.jobs p L) = some (a,s,k) ∧
      Transfer.solve p bank L = a.map (fun t => (t,s.solver)) ∧
      r ≤ s.solver.calls * unitCost m (digits p) ∧
      s.solver.calls ≤ s.solver.instructions ∧
      s.solver.calls ≤ Transfer.callsBound m p.fieldBits L.length := by
  have hf : ∀ q ∈ Transfer.jobs p L, Transfer.Fits p q := fun _ hj => Transfer.fits p L hj
  obtain ⟨a,s,hs,hp,hc,hk,_⟩ := Control.execute_spec p bank ok (sizePoly m) p.fieldBits
    le_rfl (Transfer.jobs p L) (fun q hj => (hf q hj).1)
    (by rw [poly_size]; exact fun q hj _ hb => Transfer.payload_bound p (hf q hj) hb)
  rw [path_eq] at hp
  obtain ⟨k,he,_⟩ := Packed.enact_spec p (Control.deck bank) _ hf hs
  obtain ⟨r,hr,hu⟩ := search_spec p bank ok L he
  exact ⟨a,s,k,r,hr,he,hp,hu,hk,hc.trans (Transfer.calls_bound p L)⟩

/-- The new meter retains all charges in the previously measured volume. -/
theorem paid (ok : Certified bank) {bits b s g k w r}
    (h : run p bank = some (bits,b,s,g,k,w,r)) :
    ∃ w', Assembly.run p bank = some (bits,b,s,g,k,w') ∧
      Assembly.volume g k w' b.calls s.solver.calls ≤ expense b s g k w r := by
  obtain ⟨L,b',hg,_,_,_,_,hm⟩ := Windows.generate_spec p _ (ok (Windows.slot m))
  obtain ⟨a,s',k',r',hs,hk,_,_,hc,_⟩ := all_jobs p bank ok L
  cases a with
  | none => simp [run,hg,Assembly.build_eq,hs] at h
  | some t =>
    simp [run,hg,Assembly.build_eq,hs,(finish_eq p t).1,(finish_eq p t).2] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    refine ⟨(Writeback.writeTable p t).steps,?_,?_⟩
    · simp [Assembly.run,hg,Assembly.build_eq,hk]
    · unfold Windows.Measured at hm
      unfold Assembly.volume expense Assembly.expense Packed.accounted scheduledCost
      omega

/-- This implementation still exceeds the textbook product deadline.
The negative statement concerns this implementation alone. -/
theorem expense_not_product :
    ¬ ∃ C c : ℕ, ∀ q : CuttingStockProblem 1, ∃ e : Bank 1, ∃ bits b s g k w r,
      Certified e ∧ run q e = some (bits,b,s,g,k,w,r) ∧
      expense b s g k w r ≤ Fast820.limit q C c := by
  rintro ⟨C,c,h⟩
  apply Assembly.volume_not_product
  refine ⟨C,c,fun q => ?_⟩
  obtain ⟨e,bits,b,s,g,k,w,r,ok,hr,hb⟩ := h q
  obtain ⟨w',ha,hv⟩ := paid q e ok hr
  exact ⟨e,_,_,_,_,_,w',ok,ha,hv.trans hb⟩

end CuttingStockProblem.Cells820.SearchDecode
