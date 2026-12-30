/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_3.ch7_sec7_3_lemma_7_14

/- Exercise 7.16 is a `bridge/view` recall of the Section 7.3 source-facing theorem
`flow_cover_lifting_function_is_superadditive_on_Icc`; it does not introduce a second owner for
the same superadditivity statement. -/
recall flow_cover_lifting_function_is_superadditive_on_Icc

open OrderedFlowCover SequenceIndependentLifting

/-- Restricting to the enumerated cover preserves its total and therefore λ.
Only the capacities in the cover must be nonnegative. -/
theorem exercise_7_16_on_cover {n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (C : Finset (Fin n)) (e : Fin C.card ↪ Fin n)
    (ha : ∀ j ∈ C, 0 ≤ a j) (hc : IsFlowCover a b C) (he : enumerates C e) :
    is_superadditive_on_Icc
      (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ e)) b := by
  have em (i : Fin C.card) : e i ∈ C := by
    change e i ∈ (C : Set (Fin n))
    rw [← show Set.range e = (C : Set (Fin n)) from he]
    exact ⟨i,rfl⟩
  have hm : Finset.univ.map e = C := by
    ext j
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    exact (show j ∈ Set.range e ↔ j ∈ (C : Set (Fin n)) by rw [he])
  have hs : ∑ i, (a ∘ e) i = ∑ j ∈ C, a j :=
    (Finset.sum_map Finset.univ e a).symm.trans (by rw [hm])
  have hfull : IsFlowCover (a ∘ e) b Finset.univ := ⟨by rw [hs]; exact hc.sum_gt_rhs⟩
  have hexcess : flow_cover_excess a b C = flow_cover_excess (a ∘ e) b Finset.univ := by
    rw [flow_cover_excess,flow_cover_excess,hs]
  rw [hexcess]
  exact flow_cover_lifting_function_is_superadditive_on_Icc b (a ∘ e)
    (fun i => ha _ (em i)) hfull

/-- Pointwise form for the exact lifting optimization in Lemma 7.13,
including endpoints and covers with no positive penalty. -/
theorem exercise_7_16 {n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (C : Finset (Fin n)) (e : Fin C.card ↪ Fin n)
    (ha : ∀ j, 0 ≤ a j) (hc : IsFlowCover a b C) (he : enumerates C e)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v ≤ b) :
    let f := fun z => b - sSup (flow_cover_lifting_objective_values b
      ((∑ j ∈ C, a j) - b) (a ∘ e) z)
    f u + f v ≤ f (u+v) :=
  exercise_7_16_on_cover a b C e (fun j _ => ha j) hc he
    (u:=u) (v:=v) ⟨hu,by linarith⟩ ⟨hv,by linarith⟩ ⟨add_nonneg hu hv,hs⟩
