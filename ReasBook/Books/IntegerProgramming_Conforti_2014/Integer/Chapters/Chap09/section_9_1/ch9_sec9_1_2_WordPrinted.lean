/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordSweep
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordAdjacent
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Checked

/-! Execute the printed test and size reduction at every reached round.
The subtotal covers word arithmetic, including the last successful
sweep and scan. Host permutation, dispatch and copying remain separate. -/
namespace FlatnessBits.WordPrinted
open Conforti96 PrintedRun RationalSweep RationalAdjacent Columns
variable {n : ℕ} (B : RationalBasis n)

def loop : ℕ → Change n → Option (Change n × ℕ × ℕ)
  | 0, _ => none
  | m+1, U => do
    let (V,t) ← WordSweep.run B U n
    let (j,u) ← WordAdjacent.run B V
    match j with
    | none => return (V,0,t+u)
    | some i =>
      let (W,s,r) ← loop m (interchange V i)
      return (W,s+1,t+u+r)

def run := loop B (limit B) 1

def debit (U : Change n) :=
  WordSweep.cost B U n + WordAdjacent.cost B (sweep B U n)

def total : ℕ → Change n → ℕ
  | 0, _ => 0
  | m+1, U => debit B U +
    match pick B (sweep B U n) with
    | none => 0
    | some i => total m (interchange (sweep B U n) i)

theorem replay (m : ℕ) (U : Change n) :
    loop B m U = (PrintedRun.loop B m U).map fun (V,s) ↦ (V,s,total B m U) := by
  induction m generalizing U with
  | zero => rfl
  | succ m ih =>
    cases h : pick B (sweep B U n) with
    | none =>
      simp [loop,WordSweep.execution,WordAdjacent.execution,PrintedRun.loop,h,total,debit]
    | some i =>
      cases he : PrintedRun.loop B m (interchange (sweep B U n) i) <;>
        simp [loop,WordSweep.execution,WordAdjacent.execution,PrintedRun.loop,h,total,debit,ih,he]

def cost := total B (limit B) 1

theorem execution :
    run B = (PrintedRun.run B).map fun (V,s) ↦ (V,s,cost B) := replay B _ _

theorem certified :
    ∃ V s, run B = some (V,s,cost B) ∧ s < limit B ∧ Checked.admissible B.basisMatrix V = true := by
  obtain ⟨V,s,hv,ht,hb,hs,hf,_⟩ := finished B
  refine ⟨V,s,by rw [execution,ht]; rfl,hb,?_⟩
  exact (Checked.admissible_iff _ _).mpr
    ⟨B.2,hv,of_printed B V hv ⟨hs,hf⟩⟩

end FlatnessBits.WordPrinted
