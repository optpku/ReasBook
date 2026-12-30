/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.Program

/-! Fix variables to zero on the optimal face. The LP subroutine need
only return an optimum value, even when many paths tie. -/
namespace Path412
open LPCalls ChapterOneCheck
variable (d : Net)

def avoids (u : Mask d) (p : List (Fin d.m)) := ∀ a ∈ p, u.get a = false
def possible (u : Mask d) (v : ℚ) :=
  ∃ p, (graph d).IsStPath p ∧ avoids d u p ∧ (graph d).pathLength p ≤ -(v : ℝ)

lemma path_in (hst : d.s ≠ d.t) (u : Mask d) (p : List (Fin d.m))
    (hp : (graph d).IsStPath p) (hu : avoids d u p) :
    ∃ x ∈ region (query d u).sys, value (query d u) x = -(graph d).pathLength p := by
  obtain ⟨hf,he⟩ := (graph d).path_point hst hp
  refine ⟨_,(region_iff d hst u _).mpr ⟨hf,?_⟩,?_⟩
  · intro a ha
    have e : a ∉ p := fun k => by have := hu a k; simp_all
    simp [circuit_characteristic_vector_apply,e]
  · rw [value_eq,he]

lemma supported (hst : d.s ≠ d.t) (hn : (graph d).HasNoNegativeLengthCircuit)
    (u : Mask d) (v : ℚ) :
    possible d u v ↔ ∃ x ∈ region (query d u).sys, (v : ℝ) ≤ value (query d u) x := by
  constructor
  · rintro ⟨p,hp,hu,hl⟩
    obtain ⟨x,hx,e⟩ := path_in d hst u p hp hu
    exact ⟨x,hx,by rw [e]; linarith⟩
  · rintro ⟨x,hx,e⟩
    obtain ⟨hf,hu⟩ := (region_iff d hst u x).mp hx
    obtain ⟨p,hp,hpos,hle⟩ := (graph d).supported_path_le hf hn
    rw [value_eq] at e
    refine ⟨p,hp,?_,by linarith⟩
    intro a ha
    by_contra! h
    exact (hpos a ha).not_ge (hu a (by simpa using h))

def threshold (v : ℚ) : Reply → Test
  | .empty => (false,2)
  | .unbounded => (true,2)
  | .optimum z =>
    let r := QueryBits.lt z v
    (!r.1,r.2+3)

lemma threshold_iff (q : Query) (v : ℚ) (r : Reply) (h : Answers q r) :
    (threshold v r).1 = true ↔ ∃ x ∈ region q.sys, (v : ℝ) ≤ value q x := by
  cases r with
  | empty =>
    exact iff_of_false (by simp [threshold]) (by rintro ⟨x,hx,_⟩; exact h x hx)
  | unbounded =>
    obtain ⟨x,hx,he⟩ := h v
    exact iff_of_true rfl ⟨x,hx,he.le⟩
  | optimum z =>
    simp only [threshold,Bool.not_eq_true',← Bool.not_eq_true,QueryBits.lt_iff,not_lt,
      ← Rat.cast_le (K := ℝ)]
    obtain ⟨⟨x,hx,he⟩,g⟩ := h
    exact ⟨fun hv => ⟨x,hx,by rwa [he]⟩,by rintro ⟨y,hy,hl⟩; exact hl.trans (g y hy)⟩

def target : Reply → ℚ
  | .optimum z => z
  | _ => 0

structure Given : Prop where
  distinct : d.s ≠ d.t
  path : ∃ p, (graph d).IsStPath p
  nonneg : (graph d).HasNoNegativeLengthCircuit

lemma initial (g : Given d) {r : Reply} (h : Answers (query d (blank d)) r) :
    possible d (blank d) (target r) ∧
    ∀ p, (graph d).IsStPath p → -(target r : ℝ) ≤ (graph d).pathLength p := by
  have free (p) : avoids d (blank d) p := fun _ _ => by simp [blank]
  obtain ⟨p,hp⟩ := g.path
  obtain ⟨x,hx,_⟩ := path_in d g.distinct _ p hp (free p)
  cases r with
  | empty => exact False.elim (h x hx)
  | unbounded =>
    have hf : (graph d).HasFeasibleSolution :=
      ⟨x,((region_iff d g.distinct _ x).mp hx).1⟩
    obtain ⟨y,_,hy⟩ := no_negative_length_circuit_implies_shortest_path_lp_has_optimal_solution
      (graph d) hf g.nonneg
    obtain ⟨z,hz,e⟩ := h (-(graph d).objective y)
    rw [value_eq] at e
    exact False.elim ((neg_lt_neg_iff.mp e).not_ge (hy z ((region_iff d g.distinct _ z).mp hz).1))
  | optimum v =>
    obtain ⟨⟨y,hy,e⟩,hu⟩ := h
    refine ⟨(supported d g.distinct g.nonneg _ v).mpr ⟨y,hy,e.ge⟩,?_⟩
    intro q hq
    obtain ⟨z,hz,k⟩ := path_in d g.distinct _ q hq (free q)
    have := hu z hz
    simp only [target]
    linarith

end Path412
