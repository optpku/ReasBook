/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Explicit

/-! Compute the witness-box exponent on binary words. The circuit forms
the exponent only. The count includes all calls to binary addition and
multiplication, excluding word preparation, control and final decoding. -/
namespace FlatnessBits.BoxExponent
open Binary BranchSearch.Explicit Polynomial

def vertex (w : ℕ) (x : Bits) : Option (Bits × ℕ) := do
  let (a, t) ← Binary.add x (word w 6)
  let (b, u) ← multiply a a
  let (c, v) ← multiply b a
  let (d, r) ← Binary.add c (word w 1)
  let (e, s) ← multiply d d
  let (f, p) ← multiply e e
  let (g, q) ← multiply f d
  let (h, j) ← multiply (word w 40) g
  return (h, t + u + v + r + s + p + q + j)

def circuit (w : ℕ) (n s : Bits) : Option (Bits × ℕ) := do
  let (a, t) ← Binary.add n n
  let (x, u) ← Binary.add a s
  let (v, p) ← vertex w x
  let (z, q) ← multiply x v
  let (i, r) ← Binary.add v z
  let (j, k) ← Binary.add i x
  let (l, m) ← Binary.add j (word w 4)
  let (y, h) ← multiply x l
  return (y, t + u + p + q + r + k + m + h)

def cost (w : ℕ) := 7 * addCost w + 8 * mulCost w

theorem vertex_spec (w : ℕ) (x : ℤ) :
    vertex w (word w x) =
      some (word w (40 * ((x + 6)^3 + 1)^5), 2 * addCost w + 6 * mulCost w) := by
  simp only [vertex, add_word, multiply_word, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  constructor
  · congr 1
    ring
  · ring

theorem circuit_spec (w n s : ℕ) :
    circuit w (word w n) (word w s) = some (word w (blockBound (n + n + s)), cost w) := by
  simp only [circuit, add_word, multiply_word, vertex_spec, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  constructor
  · congr 1
  · unfold cost
    ring

def width (r : ℕ) := 63 + (r + 1) * 17 + 1

theorem fits (n s : ℕ) :
    EncodingSize.integer (blockBound (n + n + s) : ℤ) ≤ width (n + s) := by
  rw [width, EncodingSize.integer_eq, Int.natAbs_natCast]
  apply Nat.add_le_add_right
  rw [Nat.size_le, pow_add, pow_mul]
  refine (majorant n s).trans_lt ?_
  exact Nat.mul_lt_mul_of_lt_of_le (show coefficient < 2^63 by decide)
    (Nat.pow_le_pow_left (show n + s + 1 < 2^(n + s + 1) from Nat.lt_two_pow_self).le 17) (by positivity)

def run (n s : ℕ) : Option (ℕ × ℕ) := do
  let w := width (n + s)
  let (z, t) ← circuit w (word w n) (word w s)
  return ((decode z).toNat, t)

theorem execution (n s : ℕ) :
    run n s = some (blockBound (n + n + s), cost (width (n + s))) := by
  simp only [run, circuit_spec, Option.bind_eq_bind, Option.bind_some, decode_word _ _ (fits n s),
    Int.toNat_natCast, Option.pure_def]

theorem certified : ∃ p : Polynomial ℕ, ∀ n s : ℕ, ∃ t,
    run n s = some (blockBound (n + n + s), t) ∧ t ≤ p.eval (n + s) := by
  let a : Polynomial ℕ := 6 * X + 3
  refine ⟨(7 * a + 8 * (X * (a + (2 * X + 2)))).comp (63 + (X + 1) * 17 + 1), ?_⟩
  intro n s
  refine ⟨_, execution n s, ?_⟩
  simp only [eval_comp, eval_add, eval_mul, eval_X, eval_ofNat, eval_one, cost,
    mulCost, addCost, doubleCost, a, width]
  exact le_rfl

end FlatnessBits.BoxExponent
