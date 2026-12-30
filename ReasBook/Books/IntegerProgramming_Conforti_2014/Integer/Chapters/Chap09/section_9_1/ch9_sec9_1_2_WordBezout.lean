/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordGcd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_PairSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore

/-! Coefficients for the two-column transformation in (9.9).
Updates are performed on words of fixed width. Only the returned
coefficients need signed decoding. Counts cover the arithmetic and
termination tests. Word preparation, host control and decoding are external. -/
namespace FlatnessBits.WordBezout
open Binary GcdRounds Polynomial

def update (x q y : Bits) : Option (Bits × ℕ) := do
  let (p, t) ← multiply q y
  let (v, u) ← WordMagnitude.neg p
  let (z, r) ← Binary.add x v
  return (z, t + u + r)

def updateCost (w : ℕ) := mulCost w + WordMagnitude.negCost w + addCost w

theorem update_spec (w : ℕ) (x q y : ℤ) :
    update (word w x) (word w q) (word w y) = some (word w (x - q*y), updateCost w) := by
  rw [update, multiply_word]
  simp only [Option.bind_eq_bind, Option.bind_some, WordMagnitude.neg_all, add_word, sub_eq_add_neg]
  rfl

def loop : ℕ → Bits → Bits → Bits → Bits → Bits → Bits → Option ((Bits × Bits) × ℕ)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, a, x, y, b, z, v => do
    let (done, t) ← WordZero.test a
    if done then return ((z, v), t)
    let (q, r, u) ← WordDivision.run b a
    let (i, j) ← update z q x
    let (k, l) ← update v q y
    let (ans, s) ← loop fuel r i k a x y
    return (ans, t + u + j + l + s)

def roundCost (w : ℕ) := w + 3 + WordDivision.cost w + updateCost w + updateCost w
def cost (w a b : ℕ) := rounds b a * roundCost w + (w + 3)

def pair (w : ℕ) (p : ℤ × ℤ) := (word w p.1, word w p.2)

theorem loop_spec (w fuel a b : ℕ) (x y z v : ℤ) (ha : a.size + 1 ≤ w)
    (hb : b.size + 1 ≤ w) (hf : rounds b a < fuel) :
    loop fuel (word w a) (word w x) (word w y) (word w b) (word w z) (word w v) =
      some (pair w (Nat.xgcdAux a x y b z v).2, cost w a b) := by
  induction fuel generalizing a b x y z v with
  | zero => omega
  | succ fuel ih =>
    rw [loop, WordZero.execution w a ha]
    by_cases h : a = 0
    · subst a
      simp [Nat.xgcd_zero_left, pair, cost, stop]
    · have hr : (b%a).size + 1 ≤ w :=
        Nat.le_trans (Nat.add_le_add_right (Nat.size_le_size (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le) 1) ha
      rw [step _ _ h] at hf
      have e := ih (b%a) a (z - (↑(b/a) : ℤ)*x) (v - (↑(b/a) : ℤ)*y) x y hr ha (by omega)
      have hc : cost w a b = roundCost w + cost w (b%a) a := by
        rw [cost, step b a h, add_mul, one_mul, cost, add_assoc]
      rw [Nat.xgcdAux_rec (Nat.pos_of_ne_zero h), ← Int.natCast_ediv, hc]
      simp only [Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq, if_neg h,
        WordDivision.execution w b a hb ha h, update_spec, e]
      rfl

def width (a b : ℕ) := a.size + b.size + 2

def run (a b : ℕ) : Option ((ℤ × ℤ) × ℕ) := do
  let w := width a b
  let ((x, y), t) ← loop (2*w+1) (word w a) (word w 1) (word w 0)
    (word w b) (word w 0) (word w 1)
  return ((decode x, decode y), t)

theorem execution (a b : ℕ) :
    run a b = some ((Nat.gcdA a b, Nat.gcdB a b), cost (width a b) a b) := by
  let w := width a b
  have he := loop_spec w (2*w+1) a b 1 0 0 1 (by unfold w width; omega)
    (by unfold w width; omega) (by have := bound b a; unfold w width; omega)
  have hs (x : ℤ) (h : x.natAbs ≤ max 1 (max a b)) : EncodingSize.integer x ≤ w := by
    rw [EncodingSize.integer_eq]
    unfold w width
    apply Nat.le_trans (Nat.add_le_add_right (Nat.size_le_size h) 1)
    rcases max_choice 1 (max a b) with h₁ | h₁
    · rw [h₁, show Nat.size 1 = 1 by decide]
      omega
    · rw [h₁]
      rcases max_choice a b with h₂ | h₂ <;> rw [h₂] <;> omega
  have hx := NormalForm.nat_coefficients a b
  change _ = some ((word w (Nat.gcdA a b), word w (Nat.gcdB a b)), _) at he
  dsimp only [run]
  rw [he]
  simp only [Option.bind_eq_bind, Option.bind_some, decode_word w _ (hs _ hx.1),
    decode_word w _ (hs _ hx.2)]
  rfl

noncomputable def updates : Polynomial ℕ := X * ((6 * X + 3) + (2 * X + 2)) +
  (2 * X + 2) + (6 * X + 3)

noncomputable def limit : Polynomial ℕ := 2 * X *
  (X + 3 + WordGcd.division + updates + updates) + (X + 3)

theorem bounded (w a b : ℕ) (ha : a.size ≤ w) : cost w a b ≤ limit.eval w := by
  simp only [limit, updates, eval_add, eval_mul, eval_X, eval_ofNat, WordGcd.division_eval,
    cost, roundCost, updateCost, mulCost, addCost, doubleCost, WordMagnitude.negCost]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ ((bound b a).trans (by omega))) _

theorem certified : ∃ p : Polynomial ℕ, ∀ a b : ℕ, ∃ t,
    run a b = some ((Nat.gcdA a b, Nat.gcdB a b), t) ∧ t ≤ p.eval (a.size + b.size) := by
  refine ⟨limit.comp (X + 2), fun a b ↦ ⟨_, execution a b, ?_⟩⟩
  rw [eval_comp, eval_add, eval_X, eval_ofNat]
  exact bounded _ _ _ (by unfold width; omega)

end FlatnessBits.WordBezout
