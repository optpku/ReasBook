/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.PathMap
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_18.ch3_sec3_18_exercise_3_24.ValueLP

/-! Classify the initial LP even before imposing the book's promises.
Zeroing the lengths in the flow decomposition proof does not change
the incidence constraints or the notion of an s,t-path. -/
namespace Path412
open LPCalls ShortestPathLinearProgram
variable (d : Net)

def Reachable := ∃ p, (graph d).IsStPath p

lemma path_of_flow {x} (h : (graph d).IsFeasible x) : Reachable d := by
  let z := { graph d with length := fun _ => 0 }
  have hz : z.HasNoNegativeLengthCircuit := by
    intro l hc
    clear hc
    have he : z.pathLength l = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        change (0:ℝ)+z.pathLength l = 0
        rw [ih,zero_add]
    exact he.ge
  obtain ⟨p,hp,_⟩ := z.supported_path_le (y:=x) h hz
  have walk (l) (u) : z.IsDirectedWalkFromTo u d.t l ↔ (graph d).IsDirectedWalkFromTo u d.t l := by
    induction l generalizing u with
    | nil => simp [IsDirectedWalkFromTo]
    | cons i l ih =>
      rw [IsDirectedWalkFromTo,IsDirectedWalkFromTo,ih]
  have verts (l) (u) : z.walkVerticesFrom u l = (graph d).walkVerticesFrom u l := by
    induction l generalizing u with
    | nil => simp [walkVerticesFrom]
    | cons i l ih =>
      rw [walkVerticesFrom,walkVerticesFrom,ih]
  exact ⟨p,(walk p d.s).mp hp.1,by rw [← verts p]; exact hp.2⟩

lemma unrestricted (hst : d.s ≠ d.t) (x : Fin d.m → ℝ) :
    x ∈ region (query d (blank d)).sys ↔ (graph d).IsFeasible x := by
  rw [region_iff d hst (blank d) x]
  simp [blank]

lemma initial_empty (hst : d.s ≠ d.t) (h : Answers (query d (blank d)) .empty) :
    ¬ Reachable d := by
  rintro ⟨p,hp⟩
  obtain ⟨x,hx,_⟩ := path_in d hst (blank d) p hp (fun _ _ => by simp [blank])
  exact h x hx

lemma initial_unbounded (hst : d.s ≠ d.t) (h : Answers (query d (blank d)) .unbounded) :
    Reachable d ∧ (graph d).HasNegativeLengthCircuit := by
  obtain ⟨x,hx,_⟩ := h 0
  have hf := (unrestricted d hst _).mp hx
  refine ⟨path_of_flow d hf,?_⟩
  by_contra hn
  have hnn : (graph d).HasNoNegativeLengthCircuit :=
    fun c hc => le_of_not_gt fun ht => hn ⟨c,hc,ht⟩
  obtain ⟨y,_,hy⟩ := no_negative_length_circuit_implies_shortest_path_lp_has_optimal_solution
    (graph d) ⟨x,hf⟩ hnn
  obtain ⟨z,hz,ht⟩ := h (-(graph d).objective y)
  rw [value_eq] at ht
  exact (neg_lt_neg_iff.mp ht).not_ge (hy z ((unrestricted d hst _).mp hz))

lemma initial_optimum (hst : d.s ≠ d.t) {v : ℚ}
    (h : Answers (query d (blank d)) (.optimum v)) : Given d := by
  obtain ⟨⟨x,hx,_⟩,hu⟩ := h
  have hf := (unrestricted d hst _).mp hx
  refine ⟨hst,path_of_flow d hf,fun c hc => le_of_not_gt fun ht => ?_⟩
  obtain ⟨y,hy,he⟩ := negative_length_circuit_implies_shortest_path_lp_unbounded
    (graph d) ⟨x,hf⟩ ⟨c,hc,ht⟩ (-(v:ℝ)-1)
  have hl := hu y ((unrestricted d hst _).mpr hy)
  rw [value_eq] at hl
  linarith

end Path412
