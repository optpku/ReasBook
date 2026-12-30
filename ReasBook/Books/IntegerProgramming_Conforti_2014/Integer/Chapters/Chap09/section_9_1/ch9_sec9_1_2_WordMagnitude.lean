/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionOps
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignBit

/-! Negation of a little-endian two's-complement word. Copy through the
least significant one, then complement all higher bits. The magnitude
routine always executes both the negation program and the sign test. -/
namespace FlatnessBits.WordMagnitude
open Binary Polynomial

def code : Program :=
  [.pop false 5 2 3, .pop false 5 3 4,
   .emit false 0, .emit true 1, .emit false 1, .halt]

def negCost (w : ℕ) : ℕ := 2 * w + 2

def neg (xs : Bits) : Option (Bits × ℕ) := FlatnessBits.run code xs (negCost xs.length)

private def pc (c : Bool) := if c then 1 else 0
private def target (c : Bool) (z : ℤ) := if c then -z - 1 else -z

private theorem arithmetic (c : Bool) (z : ℤ) :
    low (target c z) = (if c then !low z else low z) ∧
    target c z / 2 = target (c || low z) (z/2) := by
  cases c <;> by_cases h : z % 2 = 1 <;> simp [low, target, h] <;> omega

private def tick (r : Option (Bits × ℕ)) : Option (Bits × ℕ) := do
  let a ← r
  return (a.1, a.2 + 1)

private theorem loop (w : ℕ) (z : ℤ) (c : Bool) (acc : Bits) :
    execute code (negCost w) ⟨pc c, word w z, [], acc⟩ =
      some (acc.reverse ++ word w (target c z), negCost w) := by
  induction w generalizing z c acc with
  | zero =>
    rw [word, word, List.append_nil]
    cases c <;> rfl
  | succ w ih =>
    have e (b : Bool) : execute code (negCost w + 2) ⟨pc c, b :: word w (z/2), [], acc⟩ =
        tick (tick (execute code (negCost w)
          ⟨pc (c || b), word w (z/2), [], (if c then !b else b) :: acc⟩)) := by
      cases c <;> cases b <;> rfl
    rw [word, word, (arithmetic c z).1, (arithmetic c z).2,
      show negCost (w + 1) = negCost w + 2 by unfold negCost; omega, e, ih]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rfl

theorem neg_all (w : ℕ) (z : ℤ) :
    neg (word w z) = some (word w (-z), negCost w) := by
  rw [neg, word_length]
  exact loop w z false []

theorem neg_spec (w : ℕ) (z : ℤ) (h : 1 ≤ w) :
    neg (word w z) = some (word w (-z), negCost w) := by
  cases w with
  | zero => omega
  | succ k => exact neg_all (k + 1) z

def run (xs : Bits) : Option (Bool × Bits × ℕ) := do
  let (ys,t) ← neg xs
  let (sign,u) ← SignBit.test xs
  let negative := !(sign.headD false)
  return (negative, (if negative then ys else xs), t + u)

def cost (w : ℕ) := negCost w + (w + 3)

theorem execution (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    run (word w z) = some (decide (z < 0), word w (z.natAbs : ℤ), cost w) := by
  rw [run, neg_all, SignBit.test_word w z h]
  by_cases hz : z < 0
  · simp [hz, hz.not_ge, abs_of_neg hz, cost]
  · simp [hz, le_of_not_gt hz, abs_of_nonneg (le_of_not_gt hz), cost]

theorem polynomial : ∃ p : Polynomial ℕ, ∀ w, cost w + negCost w ≤ p.eval w := by
  refine ⟨5 * X + 7, fun w ↦ ?_⟩
  simp only [cost, negCost, eval_add, eval_mul, eval_X, eval_ofNat]
  omega

end FlatnessBits.WordMagnitude
