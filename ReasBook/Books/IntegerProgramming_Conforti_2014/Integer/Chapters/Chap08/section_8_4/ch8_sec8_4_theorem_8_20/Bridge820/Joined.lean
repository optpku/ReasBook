/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Bisection
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Bridge820.Demand
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Reference.Bridge

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun Polynomial

/-- Stage counters from a single successful execution. Packet and reply costs
replace the window traffic proxies. The table of kernels is a fixed input. -/
structure Bill where
  header : ℕ
  tags : ℕ
  win : Logbook
  lists : ℕ
  control : Control.Bill
  send : ℕ
  decode : ℕ
  write : ℕ

def Bill.steps (b : Bill) :=
  b.header + b.tags + BoxControl.metered b.win b.control b.lists b.send b.write + b.decode

/-- In the fixed-dimension controller, all data come from the bit string.
No implicit problem, admissible pattern or semantic inverse is passed in. -/
def execute (m : ℕ) (d : Control.Deck) (x : Word) : Option (Word × Bill) := do
  let h := header x
  let (rows,r,z) ← first m x h.out.1 d
  let l := Assembly.build h.out.2 rows
  let (some a,s,k,y) ← search m x d l.out h.out.2 | none
  let w := SearchDecode.finish x a
  return (w.out,⟨h.steps,z,r,l.steps,s,k,y,w.steps⟩)

variable {m : ℕ} (p : CuttingStockProblem m) (bank : Bank m)

noncomputable def frontPoly :=
  BoxControl.combinedPoly m (bank (Windows.slot m)) +
    Windows.labelsPoly m * (BoxPacket.visitPoly m + reader m)

noncomputable def budget :=
  headerPoly m + TagBuild.costPoly m + frontPoly bank + SearchDecode.estimate bank

theorem front_spec (ok : Certified bank) :
    ∃ L r, BoxControl.run p (ports p) (Control.deck bank) (Windows.windows p) = some (L,r) ∧
      Windows.generate p (bank (Windows.slot m)) = some (L,r.wire) ∧
      BoxControl.charged r ≤ (frontPoly bank).eval p.fieldBits := by
  obtain ⟨L,r,h,hg,_,_,_,_,_,_,hc⟩ :=
    BoxControl.connected p bank ok (ports p) ((BoxPacket.visitPoly m).eval p.fieldBits)
      ((reader m).eval p.fieldBits) rfl rfl
      (fun a _ => ports_spec p _ (ok (Windows.slot m)) a)
  rw [frontPoly,eval_add,eval_mul,eval_add,Windows.eval_labels]
  exact ⟨L,r,h,hg,hc⟩

theorem splice (ok : Certified bank) {L : p.Plan} {r : Logbook}
    (h : BoxControl.run p (ports p) (Control.deck bank) (Windows.windows p) = some (L,r))
    (hg : Windows.generate p (bank (Windows.slot m)) = some (L,r.wire))
    {bits b s g k w y}
    (hr : SearchDecode.run p bank = some (bits,b,s,g,k,w,y)) :
    ∃ u, u ≤ k ∧ b = r.wire ∧
      execute m (Control.deck bank) (input p) = some (bits,
        ⟨(header (input p)).steps,(TagBuild.run (input p)).steps,r,g,s,u,y,w⟩) := by
  cases hx : SearchDecode.enact p bank (Transfer.jobs p L) with
  | none => simp [SearchDecode.run,hg,Assembly.build_eq,hx] at hr
  | some z =>
    obtain ⟨(_|a),s',k',y'⟩ := z
    · simp [SearchDecode.run,hg,Assembly.build_eq,hx] at hr
    obtain ⟨u,hu,hk⟩ := search_le p bank _ hx
    simp [SearchDecode.run,hg,Assembly.build_eq,hx] at hr
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hr
    refine ⟨u,hk,rfl,?_⟩
    simp [execute,header_out,first_eq p bank ok,h,build_rows,map_steps,hu]

theorem balance (b : Bill) :
    b.steps + b.win.wire.sent + b.win.wire.received =
      b.header + b.tags + b.win.steps + b.win.packet + b.win.reply +
      SearchDecode.expense b.win.wire b.control b.lists b.send b.write b.decode := by
  have h := BoxControl.replace_wire b.win b.control b.lists b.send b.write
  unfold BoxControl.expense at h
  unfold Bill.steps SearchDecode.expense
  omega

theorem execute_spec (ok : Certified bank) :
    ∃ bits b t, execute m (Control.deck bank) (input p) = some (bits,b) ∧
      Fast820.unpack p bits = some t ∧
      (Windows.windows p).length ≤ b.win.steps ∧
      b.steps ≤ (budget bank).eval p.fieldBits ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand := by
  obtain ⟨L,r,h,hg,hc⟩ := front_spec p bank ok
  obtain ⟨bits,b,s,g,k,w,y,t,hr,_,_,_,he,ht,ho⟩ := SearchDecode.run_spec p bank ok
  obtain ⟨u,hu,rfl,hx⟩ := splice p bank ok h hg hr
  refine ⟨bits,_,t,hx,ht,BoxControl.run_min p _ _ _ h,?_,ho⟩
  have hz := (TagBuild.run_spec p).2.2
  rw [budget,eval_add,eval_add,eval_add]
  simp only [Bill.steps,header_cost,BoxControl.metered]
  unfold SearchDecode.expense Assembly.expense Combined.Packed.accounted Combined.scheduledCost at he
  omega

theorem fixed (m : ℕ) :
    ∃ (d : Control.Deck) (P : Polynomial ℕ), ∀ q : CuttingStockProblem m,
      ∃ bits b t, execute m d (input q) = some (bits,b) ∧
        b.steps ≤ P.eval q.fieldBits ∧ Fast820.unpack q bits = some t ∧
        ExactDemand q.demand (q.tableUsage t) ∧ (q.tableUsage t).IsOptimal q.demand ∧
        Reference.Optimal (Reference.sizes q) q.demand (q.tableUsage t).patternCount ∧
        Reference.bins (q.tableUsage t).patternCount = (q.tableUsage t).objective := by
  obtain ⟨e,he⟩ := bank_exists m
  refine ⟨Control.deck e,budget e,fun q => ?_⟩
  obtain ⟨bits,b,t,h,ht,_,hc,hd,ho⟩ := execute_spec q e he
  exact ⟨bits,b,t,h,hc,ht,hd,ho,(Reference.optimal_iff q _).mpr ⟨hd,ho⟩,Reference.bins_extend q _⟩

end CuttingStockProblem.Cells820.Bridge820
