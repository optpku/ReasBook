/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerLevels
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndpointFloor

/-! Generate exactly the integer layers of two rational endpoints with
word operations. The bound charges the two endpoint computations once. -/
namespace FlatnessBits.MeasuredLevels
open Polynomial

def run (l u : ℚ) : Option (List ℤ × ℕ) := do
  let (a, v) ← EndpointFloor.ceilRun l
  let (b, w) ← EndpointFloor.run u
  let (js, t) ← IntegerLevels.run a b
  return (js, v + w + t)

theorem certified : ∃ p : Polynomial ℕ, ∀ l u : ℚ, ∃ t,
    run l u = some (Levels.levels l u, t) ∧
    t ≤ ((Levels.levels l u).length + 1) *
      p.eval (max (EncodingSize.rational l) (EncodingSize.rational u)) := by
  obtain ⟨p, hp⟩ := EndpointFloor.ceil_certified
  obtain ⟨q, hq⟩ := EndpointFloor.certified
  obtain ⟨r, hr⟩ := IntegerLevels.certified
  refine ⟨p + q + r.comp (X + 1), ?_⟩
  intro l u
  obtain ⟨v, hv, bv⟩ := hp l
  obtain ⟨w, hw, bw⟩ := hq u
  obtain ⟨t, ht, bt⟩ := hr ⌈l⌉ ⌊u⌋
  refine ⟨v + w + t, ?_, ?_⟩
  · simp only [run, hv, hw, ht, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  · let s := max (EncodingSize.rational l) (EncodingSize.rational u)
    have h : max (EncodingSize.integer ⌈l⌉) (EncodingSize.integer ⌊u⌋) ≤ s + 1 := by
      have hl := EndpointSize.ceil l
      have hu := EndpointSize.floor u
      unfold s
      omega
    have e : (Levels.levels l u).length = LevelCounter.span ⌈l⌉ ⌊u⌋ := Levels.length_eq l u
    rw [eval_add, eval_add, eval_comp, eval_add, eval_X, eval_one, Nat.mul_add, e]
    refine Nat.add_le_add ?_ (bt.trans (Nat.mul_le_mul_left _ (evalMono _ h)))
    have hb := Nat.add_le_add (bv.trans (evalMono p (le_max_left _ (EncodingSize.rational u))))
      (bw.trans (evalMono q (le_max_right (EncodingSize.rational l) _)))
    rw [Nat.succ_mul]
    exact hb.trans (Nat.le_add_left _ _)

end FlatnessBits.MeasuredLevels
