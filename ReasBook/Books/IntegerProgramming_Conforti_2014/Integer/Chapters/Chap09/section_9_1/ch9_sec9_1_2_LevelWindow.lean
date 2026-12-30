/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LevelWidth

namespace FlatnessBits.LevelWindow
open Binary LevelWalk Polynomial BitRoutine
attribute [local irreducible] body

def bound (k l : ℕ) := (k+1)*body.fuel (LevelWidth.width k l)
theorem poly (k : ℕ) : ∃ p : Polynomial ℕ, ∀ l, p.eval l = bound k l := by
  obtain ⟨q,hq⟩ := body.polynomial
  exact ⟨C (k+1)*q.comp (C (k+2)*(X+C (8*k))),fun l => by
    simp only [eval_mul,eval_comp,eval_add,eval_X,eval_C,hq,bound,LevelWidth.width]⟩

def machine (k : ℕ) := Iterate.routine body.code (bound k) (poly k)
def routine (k : ℕ) := init.seq (machine k)

theorem window (a b : ℤ) (k : ℕ) (hk : (b-a+1).toNat ≤ k) :
    (routine k).Emits (packet a b) (data a (b-a+1).toNat) := by
  let j := (b-a+1).toNat
  have h := LevelWidth.path a b k j hk le_rfl
  have he := done (a+j) b (data a j) (by unfold j; omega)
  obtain ⟨t,ht,hb⟩ := RowLoop.price he (LevelWidth.capacity a b k j hk)
  obtain ⟨u,hu,hl⟩ := h (.last ht)
  apply chain (start a b)
  refine Iterate.emits body.code (poly k) hu (hl.trans ?_)
  rw [bound,Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hk) hb

def output (js : List ℤ) := js.flatMap field

theorem listing (l r : ℚ) (k : ℕ) (hk : (Levels.levels l r).length ≤ k) :
    (routine k).Emits (EndRange.bounds l r) (output (Levels.levels l r)) := by
  rw [Levels.length_eq] at hk
  rw [output,Levels.levels,List.flatMap_map]
  simpa only [data, EndRange.bounds, packet] using window ⌈l⌉ ⌊r⌋ k hk

end FlatnessBits.LevelWindow
