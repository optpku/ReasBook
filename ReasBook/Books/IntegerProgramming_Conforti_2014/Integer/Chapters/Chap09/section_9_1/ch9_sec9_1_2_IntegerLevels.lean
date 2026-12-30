/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelCounter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelStep
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndpointSize

/-! Instantiation of the interval loop with signed word comparison and increment.
Every value tested lies between the starting value and the larger of that
value and the successor of the upper endpoint. -/
namespace FlatnessBits.IntegerLevels
open LevelCounter Polynomial

def counter : Counter where
  next := LevelStep.run
  follows := by
    intro a b j t h
    rw [LevelStep.execution] at h
    by_cases hab : a ≤ b
    · rw [if_pos hab] at h
      exact ⟨hab, (Option.some.inj (Prod.mk.inj (Option.some.inj h)).1).symm⟩
    · simp [hab] at h

def run := loop counter

theorem certified : ∃ p : Polynomial ℕ, ∀ a b : ℤ,
    ∃ t, run a b = some (sequence a b, t) ∧
      t ≤ (span a b + 1) * p.eval (max (EncodingSize.integer a) (EncodingSize.integer b)) := by
  obtain ⟨p, hp⟩ := LevelStep.certified
  refine ⟨p.comp (X + 1 + X), ?_⟩
  intro a b
  rw [eval_comp, eval_add, eval_add, eval_X, eval_one]
  apply bounded
  intro j ha hb
  obtain ⟨t, ht, bt⟩ := hp j b
  refine ⟨t, ht, bt.trans (evalMono p ?_)⟩
  have hj := EndpointSize.between ha hb
  have he := LevelStep.succ_size b
  rcases le_total a (b + 1) with h | h
  · rw [max_eq_right h] at hj
    omega
  · rw [max_eq_left h] at hj
    omega

end FlatnessBits.IntegerLevels
