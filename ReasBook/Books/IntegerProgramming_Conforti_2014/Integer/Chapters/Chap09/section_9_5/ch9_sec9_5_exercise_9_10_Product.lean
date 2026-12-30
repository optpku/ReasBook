/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Word
import Mathlib.Tactic.Ring

/-! Fixed-width products for (9.9). The accumulated cost is exactly the sum
of the returned subprogram costs. It excludes list construction and dispatch. -/

namespace FlatnessBits.Binary

/-- Read the little-endian multiplier from its tail, doubling the partial result
before adding either the multiplicand or a zero word of the same width. -/
def product (add : Bits → Bits → Option (Bits × ℕ)) (double : Bits → Option (Bits × ℕ))
    (x y : Bits) : Option (Bits × ℕ) :=
  match x with
  | [] => some (List.replicate y.length false, 0)
  | b :: xs => do
    let (u, t) ← product add double xs y
    let (v, d) ← double u
    let (z, c) ← add v (if b then y else List.replicate y.length false)
    return (z, t + (c + d))

private theorem zero_bits (w : ℕ) : List.replicate w false = word w 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [word, List.replicate_succ, ih, low]

/-- Adding a multiple of the modulus preserves the entire output word. -/
theorem word_add_period (w : ℕ) (x z : ℤ) : word w (x + 2^w*z) = word w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    have step : x + 2^(w+1)*z = x + 2*(2^w*z) := by ring
    rw [step, word, word, show (x + 2*(2^w*z))/2 = x/2 + 2^w*z by omega, ih]
    unfold low
    rw [show (x + 2*(2^w*z)) % 2 = x % 2 by omega]

variable {add : Bits → Bits → Option (Bits × ℕ)} {double : Bits → Option (Bits × ℕ)}
  {w ca cd : ℕ}
  (ha : ∀ u v : ℤ, add (word w u) (word w v) = some (word w (u + v), ca))
  (hd : ∀ u : ℤ, double (word w u) = some (word w (2 * u), cd))

include ha hd in
/-- The product of a k-bit multiplier and a w-bit word is represented
up to a multiple of 2^k, allowing negative integers as well. -/
theorem product_prefix (k : ℕ) (x y : ℤ) :
    ∃ z : ℤ, product add double (word k x) (word w y) =
      some (word w (x*y + 2^k*z), k*(ca+cd)) := by
  induction k generalizing x with
  | zero =>
    refine ⟨-(x*y), ?_⟩
    simp [word, product, zero_bits]
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih (x/2)
    refine ⟨z, ?_⟩
    have pick : (if low x then word w y else List.replicate (word w y).length false) =
        word w ((x%2)*y) := by
      by_cases e : x % 2 = 1
      · simp [low, e]
      · simp [low, show x % 2 = 0 by omega, zero_bits]
    have step : 2*(x/2*y + 2^k*z) + x%2*y = x*y + 2^(k+1)*z := by
      calc
        _ = (2*(x/2) + x%2)*y + 2^(k+1)*z := by ring
        _ = _ := by rw [show 2*(x/2) + x%2 = x by omega]
    rw [word, product, hz, pick]
    simp only [Option.bind_eq_bind, Option.bind, Option.pure_def, hd, ha, step, Nat.succ_mul]

include ha hd in
theorem product_word (x y : ℤ) :
    product add double (word w x) (word w y) = some (word w (x*y), w*(ca+cd)) := by
  obtain ⟨z, hz⟩ := product_prefix ha hd w x y
  rwa [word_add_period] at hz

end FlatnessBits.Binary
