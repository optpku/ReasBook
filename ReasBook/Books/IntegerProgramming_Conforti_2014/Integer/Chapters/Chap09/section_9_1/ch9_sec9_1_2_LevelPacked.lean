/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelChildFields

namespace FlatnessBits.LevelPacked
open BranchSearch Binary Polynomial
variable {m n : ℕ}

open EncodingSize (integerVector)
open LevelChildFields LayerSlices
open DescentShared (pair)

def run (c : Cut n) (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ)
    (g : ℕ) (js : List ℤ) := do
  let (xs,t) ← LevelScreen.run g js
  let (ys,u) ← LevelCursor.run (body c A b) xs
  return (ys,t+u)

theorem selected (c : Cut n) (js : List ℤ) :
    js.filter (LevelMarks.mark (coefficientGcd c.d).natAbs) = allowed c js := by
  unfold allowed
  congr 1
  funext j
  rw [LevelMarks.mark,OriginWords.sign]

theorem assembled (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ} (c : Cut n)
    (A : Matrix (Fin m) (Fin (n+1)) ℚ) (b : Fin m → ℚ) (js : List ℤ) (s : ℕ),
    rational_linear_system_encoding_size A b ≤ s → integerVector c.d ≤ s →
    (∀ i k, EncodingSize.integer (c.T i k) ≤ s) →
    js.length ≤ s → (∀ j ∈ js, EncodingSize.integer j ≤ s) →
    ∃ t, run c A b (coefficientGcd c.d).natAbs js =
      some (PortBatch.pack ((allowed c js).map (pair c A b)),t) ∧
      t + (PortBatch.pack ((allowed c js).map (pair c A b))).length ≤ p.eval s := by
  obtain ⟨p,hp⟩ := LevelScreen.screened
  obtain ⟨q,hq⟩ := bounded n
  refine ⟨p + LevelVisit.budget q,?_⟩
  intro m c A b js s hs hd ht hl hj
  obtain ⟨t,h,bh⟩ := hp (coefficientGcd c.d).natAbs s js ((RowGcd.size _).trans hd) hl hj
  rw [selected] at h
  have hv := LevelVisit.completed (body c A b) (entry ∘ pair c A b) q s (allowed c js)
    ((List.length_filter_le _ _).trans hl)
    (fun j h => hj j (List.mem_filter.mp h).1)
    (fun j h => hq c A b j s (of_decide_eq_true (List.mem_filter.mp h).2) hs hd
      (hj j (List.mem_filter.mp h).1) ht)
  rw [← pack,List.flatMap_map]
  obtain ⟨u,hu,bu⟩ := hv
  simp only [Function.comp_def] at hu bu
  refine ⟨t+u,?_,?_⟩
  · simp only [run,h,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · rw [eval_add]
    omega

end FlatnessBits.LevelPacked
