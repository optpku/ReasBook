/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.TagBuild.Input

/-! Polynomial bounds in the padded field length, for each fixed dimension.
These charge local generation alone, before any feasibility requests. -/
namespace CuttingStockProblem.Cells820.TagBuild
open BitRun Polynomial

noncomputable def tagsPoly (m : ℕ) : Polynomial ℕ :=
  let b := X+C 1
  let j := C (2*(m+2))
  (C 1+C 2*b*(b+C 1)) + C (rangeCost (2*(m+2))) + b*(C 6*j+C 4) +
    b*(C 6*b+C 4)+b*j*(C 6*(b*b)+C 4)+C 7

noncomputable def countPoly (m : ℕ) : Polynomial ℕ :=
  (X+C 1)*C (2*(m+2))*((X+C 1)*(X+C 1))

noncomputable def activePoly (m : ℕ) : Polynomial ℕ :=
  let d := m+2
  let f := C (2*(1+2*d*(2*d+3)))+C 70*(X+C (2*d+8)+C 5)
  tagsPoly m + countPoly m * (f+C 2*X+C 9) + C 2

noncomputable def windowPoly (m : ℕ) : Polynomial ℕ :=
  let n := countPoly m
  activePoly m + C (m+1)*(C 6*(n+C 1)^(m+1)+C 4*n+C 2) +
    C 4*Windows.labelsPoly m + C 4

noncomputable def costPoly (m : ℕ) : Polynomial ℕ :=
  (C 4*X+C 2*(C m*X)+C 6*C m+C 10) + windowPoly m + C 4*Windows.labelsPoly m+C 2

theorem eval_tags (m L : ℕ) : (tagsPoly m).eval L = tagsCost m L := by
  simp only [tagsPoly,tagsCost,eval_add,eval_mul,eval_C,eval_X,rangeCost]

theorem eval_count (m L : ℕ) : (countPoly m).eval L = count m L := by
  simp only [countPoly,count,eval_add,eval_mul,eval_C,eval_X]

theorem eval_active (m L : ℕ) : (activePoly m).eval L = activeCost m L := by
  simp only [activePoly,activeCost,itemCost,fee,width,eval_add,eval_mul,eval_C,eval_X,
    eval_count,eval_tags]

theorem eval_window (m L : ℕ) : (windowPoly m).eval L = windowCost m L := by
  simp only [windowPoly,windowCost,eval_add,eval_mul,eval_C,eval_pow,
    eval_count,eval_active,Windows.eval_labels]

theorem eval_cost (m L : ℕ) : (costPoly m).eval L = cost m L := by
  simp only [costPoly,cost,readCost,eval_add,eval_mul,eval_C,eval_X,
    eval_window,Windows.eval_labels]

variable {m : ℕ} (p : CuttingStockProblem m)

theorem run_spec :
    (readWindows (input p)).out =
      ⟨m,p.fieldBits,(Windows.windows p).map fun a => (a,table p a)⟩ ∧
    (run (input p)).out = (Windows.windows p).map (table p) ∧
    (run (input p)).steps ≤ (costPoly m).eval p.fieldBits :=
  ⟨readWindows_out p,run_out p,by rw [eval_cost]; exact run_le p⟩

theorem stages :
    (tags m p.fieldBits).out = Windows.tags m p.fieldBits ∧
    (tags m p.fieldBits).steps = (tagsPoly m).eval p.fieldBits ∧
    (active m p.fieldBits (enc p.stockWidth)).out = (Windows.active p).map (item p) ∧
    (active m p.fieldBits (enc p.stockWidth)).steps ≤ (activePoly m).eval p.fieldBits ∧
    (windows m p.fieldBits (enc p.stockWidth)).out =
      (Windows.windows p).map (fun a => (a,table p a)) ∧
    (windows m p.fieldBits (enc p.stockWidth)).steps ≤ (windowPoly m).eval p.fieldBits := by
  rw [eval_tags,eval_active,eval_window]
  exact ⟨tags_out _ _,tags_steps _ _,active_out p,active_steps p,windows_out p,windows_steps p⟩

end CuttingStockProblem.Cells820.TagBuild
