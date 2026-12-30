/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordGcd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore

/-! Rounding the two rational endpoints in Exercise 9.10. Signed division
uses a magnitude division and a one-unit correction precisely for a negative
numerator with nonzero remainder. Both candidate words are computed.
Counts include all word arithmetic and tests. Preparation of the words,
selection by the resulting flags and final decoding remain external. -/
namespace FlatnessBits.EndpointFloor
open Binary Polynomial

def divide (w : ℕ) (x d : Bits) : Option (Bits × ℕ) := do
  let (negative, a, t) ← WordMagnitude.run x
  let (q, r, u) ← WordDivision.run a d
  let (exact, v) ← WordZero.test r
  let (z, b) ← WordMagnitude.neg q
  let (prev, c) ← Binary.add z (word w (-1))
  return (if negative then (if exact then z else prev) else q, t + u + v + b + c)

def cost (w : ℕ) := WordMagnitude.cost w + WordDivision.cost w + (w + 3) +
  WordMagnitude.negCost w + addCost w

theorem divide_spec (w : ℕ) (x : ℤ) (d : ℕ) (hx : EncodingSize.integer x ≤ w)
    (hd : d.size + 1 ≤ w) (hne : d ≠ 0) :
    divide w (word w x) (word w d) = some (word w (x / ↑d), cost w) := by
  have ha := hx
  rw [EncodingSize.integer_eq] at ha
  have hr : (x.natAbs % d).size + 1 ≤ w :=
    (Nat.add_le_add_right (Nat.size_le_size (Nat.mod_le _ _)) _).trans ha
  simp only [divide, WordMagnitude.execution w x hx, Option.bind_eq_bind, Option.bind_some,
    WordDivision.execution w _ d ha hd hne, WordZero.execution w _ hr,
    WordMagnitude.neg_all, add_word, Option.pure_def, cost, decide_eq_true_eq]
  by_cases h : x < 0
  · have eq : x / (d : ℤ) = -((x.natAbs / d : ℕ) : ℤ) -
        if x.natAbs % d = 0 then 0 else 1 := by
      conv => lhs; arg 1; rw [show x = -(x.natAbs : ℤ) by omega]
      rw [Int.neg_ediv, Int.sign_eq_one_of_pos (by omega)]
      simp only [Int.natCast_dvd_natCast,
        Nat.dvd_iff_mod_eq_zero, Int.natCast_ediv]
    rw [if_pos h, eq]
    split <;> simp [sub_eq_add_neg]
  · have eq : ((x.natAbs / d : ℕ) : ℤ) = x / ↑d := by
      rw [Int.natCast_ediv, show (x.natAbs : ℤ) = x by omega]
    rw [if_neg h, eq]

theorem floor_size (q : ℚ) : EncodingSize.integer ⌊q⌋ ≤ EncodingSize.rational q := by
  rw [EncodingSize.integer_eq, EncodingSize.rational_eq,
    show ⌊q⌋ = q.num / ↑q.den from Rat.floor_def q]
  have := Nat.size_le_size (Int.natAbs_ediv_le_natAbs q.num q.den)
  omega

theorem ceil_size (q : ℚ) : EncodingSize.integer ⌈q⌉ ≤ EncodingSize.rational q := by
  simpa only [Int.floor_neg, EncodingSize.integer_eq, EncodingSize.rational_eq, Rat.neg_num,
    Rat.neg_den, Int.natAbs_neg] using floor_size (-q)

def run (q : ℚ) : Option (ℤ × ℕ) := do
  let w := EncodingSize.rational q
  let (z, t) ← divide w (word w q.num) (word w q.den)
  return (decode z, t)

def ceilRun (q : ℚ) : Option (ℤ × ℕ) := do
  let w := EncodingSize.rational q
  let (n, t) ← WordMagnitude.neg (word w q.num)
  let (z, u) ← divide w n (word w q.den)
  let (r, v) ← WordMagnitude.neg z
  return (decode r, t + u + v)

theorem rounded (w : ℕ) (q : ℚ) (h : EncodingSize.rational q ≤ w) :
    divide w (word w q.num) (word w q.den) = some (word w ⌊q⌋, cost w) := by
  rw [show ⌊q⌋ = q.num / ↑q.den from Rat.floor_def q]
  rw [EncodingSize.rational_eq] at h
  exact divide_spec _ _ _ (by rw [EncodingSize.integer_eq]; omega) (by omega) q.den_ne_zero

theorem execution (q : ℚ) : run q = some (⌊q⌋, cost (EncodingSize.rational q)) := by
  simp only [run, rounded _ q le_rfl, Option.bind_eq_bind, Option.bind_some,
    decode_word _ _ (floor_size q), Option.pure_def]

theorem ceil_execution (q : ℚ) :
    let w := EncodingSize.rational q
    ceilRun q = some (⌈q⌉, WordMagnitude.negCost w + cost w + WordMagnitude.negCost w) := by
  have h : EncodingSize.rational (-q) ≤ EncodingSize.rational q := by
    simp [EncodingSize.rational_eq, Rat.neg_num, Rat.neg_den]
  have hd := rounded _ (-q) h
  rw [Rat.neg_num, Rat.neg_den, Int.floor_neg] at hd
  simp only [ceilRun, WordMagnitude.neg_all, hd, Option.bind_eq_bind, Option.bind_some,
    neg_neg, decode_word _ _ (ceil_size q), Option.pure_def]

noncomputable def bound : Polynomial ℕ :=
  (2 * X + 2 + (X + 3)) + WordGcd.division + (X + 3) + (2 * X + 2) + (6 * X + 3)

theorem eval_bound (w : ℕ) : bound.eval w = cost w := by
  simp only [bound, cost, WordMagnitude.cost, WordMagnitude.negCost, addCost, eval_add,
    eval_mul, eval_X, eval_ofNat, WordGcd.division_eval]

theorem certified : ∃ p : Polynomial ℕ, ∀ q : ℚ, ∃ t, run q = some (⌊q⌋, t) ∧
    t ≤ p.eval (EncodingSize.rational q) :=
  ⟨bound, fun q ↦ ⟨_, execution q, (eval_bound _).symm.le⟩⟩

theorem ceil_certified : ∃ p : Polynomial ℕ, ∀ q : ℚ, ∃ t, ceilRun q = some (⌈q⌉, t) ∧
    t ≤ p.eval (EncodingSize.rational q) := by
  refine ⟨(2 * X + 2) + bound + (2 * X + 2), fun q ↦ ⟨_, ceil_execution q, ?_⟩⟩
  simp only [eval_add, eval_mul, eval_X, eval_ofNat, eval_bound, WordMagnitude.negCost, le_refl]

end FlatnessBits.EndpointFloor
