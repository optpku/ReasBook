/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Assembly.Run
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxDecode.Port

namespace CuttingStockProblem.Cells820.Bridge820
open BitRun Assembly

abbrev RawJob := List Vec × ℕ

lemma map_plans {α β : Type} (f : α → β) (l : List α) (k : ℕ) :
    plans (l.map f) k = (plans l k).map (List.map f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [plans,ih,List.map_flatMap,List.flatMap_map,Function.comp_def]

lemma map_steps {α β : Type} (f : α → β) (ds : List ℕ) (l : List α) :
    (build ds (l.map f)).steps = (build ds l).steps := by
  simp only [build,bind_steps,cartesian_steps,(prefixes_spec _ _).2,(prefixes_spec _ _).1,
    plans_length,List.length_map]

variable {m : ℕ} (p : CuttingStockProblem m)

def job (q : Job p) : RawJob := (q.1.map (BoxDecode.row p),q.2)

/-- The actual rows of decoded bits suffice for the expansion. Repetitions
and order are preserved, so early termination has the same meaning. -/
theorem build_rows (L : p.Plan) :
    (build (List.ofFn p.demand) (L.map (BoxDecode.row p))).out =
      (Transfer.jobs p L).map (job p) := by
  simp only [build,bind_out,expand_spec,visit_spec,pure_out,(prefixes_spec _ _).1,
    (repeat_spec _ _).1,(slots_spec _).1,indices_eq,List.length_ofFn,Nat.zero_add]
  simp [Transfer.jobs,map_plans,List.map_flatMap,List.flatMap_map,Function.comp_def,job]

variable (bank : Bank m)

/-- Requests are supplied by the window stage. The second charge is
only for building the ordered list, separate from decoding the replies. -/
def jobs : Option (List RawJob × Windows.Bill × ℕ × ℕ) := do
  let (rows,b,d) ← BoxDecode.generate p (bank (Windows.slot m))
  let l := build (List.ofFn p.demand) rows
  return (l.out,b,d,l.steps)

theorem jobs_spec (ok : Certified bank) :
    ∃ L b d g, Windows.generate p (bank (Windows.slot m)) = some (L,b) ∧
      jobs p bank = some ((Transfer.jobs p L).map (job p),b,d,g) ∧
      Windows.Covers p L ∧ L.length ≤ Windows.limit m p.fieldBits ∧
      d = b.received + L.length*(2*m+4) ∧ d ≤ 2*b.received+b.calls ∧
      d ≤ (p.fieldBits+1)^((m+5)*(m+1)+(m+4)) ∧
      g = (build (List.ofFn p.demand) L).steps ∧
      g ≤ 64*((m+2)*2^m) * countBound m p.fieldBits := by
  obtain ⟨L,b,hw,hr,hc,hl,_,_,_,hd,he⟩ :=
    BoxDecode.generate_spec p (bank (Windows.slot m)) (ok (Windows.slot m))
  refine ⟨L,b,BoxDecode.charge m b L.length,(build (List.ofFn p.demand) L).steps,
    hw,?_,hc,hl,rfl,hd,he.trans (BoxDecode.estimate_power _ _ (Nat.succ_pos _)),
    rfl,build_bound p L hl⟩
  simp [jobs,hr,build_rows,map_steps]

end CuttingStockProblem.Cells820.Bridge820
