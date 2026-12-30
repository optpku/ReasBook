/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBezout

/-! The two-coordinate change in (9.9). Both exact divisions receive the
computed gcd word. All four signs use word negation. The subtotal includes
executed arithmetic and the zero test, excluding host control, word
preparation, decoding and matrix assembly. -/
namespace FlatnessBits.PairWords
open Polynomial Binary
open scoped Matrix

def width (x y : ℤ) := EncodingSize.integer x + EncodingSize.integer y

def signed (negative : Bool) (xs : Bits) : Option (ℤ × ℕ) := do
  let (ys, t) ← WordMagnitude.neg xs
  return (decode (if negative then ys else xs), t)

theorem signed_spec (w : ℕ) (b : Bool) (z v : ℤ)
    (e : (if b then -z else z) = v) (h : EncodingSize.integer v ≤ w) :
    signed b (word w z) = some (v, WordMagnitude.negCost w) := by
  subst v
  cases b <;> simp only [signed, WordMagnitude.neg_all, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def] <;> simp_all only [Bool.false_eq_true, if_false,
      if_true, decode_word]

theorem coeff_left (x y : ℤ) :
    (if decide (x < 0) then -Nat.gcdA x.natAbs y.natAbs else Nat.gcdA x.natAbs y.natAbs)
      = Int.gcdA x y := by
  cases x <;> simp [Int.gcdA]

theorem coeff_right (x y : ℤ) :
    (if decide (y < 0) then -Nat.gcdB x.natAbs y.natAbs else Nat.gcdB x.natAbs y.natAbs)
      = Int.gcdB x y := by
  cases y <;> simp [Int.gcdB]

theorem quotient (x : ℤ) (g : ℕ) (h : (g : ℤ) ∣ x) :
    (if decide (x < 0) then -(↑(x.natAbs/g) : ℤ) else ↑(x.natAbs/g)) = x/g := by
  rw [Int.natCast_ediv, Int.natCast_natAbs]
  by_cases hx : x < 0
  · simp [hx, abs_of_neg hx, Int.neg_ediv_of_dvd h]
  · simp [hx, abs_of_nonneg (le_of_not_gt hx)]

theorem opposite (y : ℤ) (g : ℕ) (h : (g : ℤ) ∣ y) :
    (if !decide (y < 0) then -(↑(y.natAbs/g) : ℤ) else ↑(y.natAbs/g)) = -(y/g) := by
  rw [← quotient y g h]
  cases decide (y < 0) <;> simp

theorem gcd_width (x y : ℤ) : (Int.gcd x y).size + 1 ≤ width x y := by
  simp only [width, EncodingSize.integer_eq, Int.gcd_eq_natAbs]
  by_cases h : x.natAbs = 0
  · rw [h, Nat.gcd_zero_left]
    omega
  · have := Nat.size_le_size (Nat.gcd_le_left y.natAbs (Nat.pos_of_ne_zero h))
    omega

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def finish (w : ℕ) (a b : Bool) (u v g : Bits) :
    Option (Mat × ℕ) := do
  let ((s, t), k) ← WordBezout.run (decode u).toNat (decode v).toNat
  let (p, _, r) ← WordDivision.run u g
  let (q, _, l) ← WordDivision.run v g
  let (s', i₁) ← signed a (word w s)
  let (t', i₂) ← signed b (word w t)
  let (p', i₃) ← signed a p
  let (q', i₄) ← signed (!b) q
  return (!![s', q'; t', p'], k+r+l+i₁+i₂+i₃+i₄)

def rest (w k : ℕ) := k + WordDivision.cost w + WordDivision.cost w +
  WordMagnitude.negCost w + WordMagnitude.negCost w +
  WordMagnitude.negCost w + WordMagnitude.negCost w

theorem finish_spec (x y : ℤ) {k : ℕ}
    (hf : WordBezout.run x.natAbs y.natAbs = some ((Nat.gcdA x.natAbs y.natAbs,
      Nat.gcdB x.natAbs y.natAbs), k)) (h : ¬ (x = 0 ∧ y = 0)) :
    finish (width x y) (decide (x < 0)) (decide (y < 0))
      (word (width x y) x.natAbs) (word (width x y) y.natAbs)
      (word (width x y) (Int.gcd x y)) =
      some (NormalForm.pair x y, rest (width x y) k) := by
  let w := width x y
  let g := Int.gcd x y
  have hx : x.natAbs.size + 1 ≤ w := by simp [w, width, EncodingSize.integer_eq]
  have hy : y.natAbs.size + 1 ≤ w := by simp [w, width, EncodingSize.integer_eq]
  have ex : EncodingSize.integer (x.natAbs : ℤ) ≤ w := by
    simpa only [EncodingSize.integer_eq, Int.natAbs_natCast] using hx
  have ey : EncodingSize.integer (y.natAbs : ℤ) ≤ w := by
    simpa only [EncodingSize.integer_eq, Int.natAbs_natCast] using hy
  have hg : g ≠ 0 := mt Int.gcd_eq_zero_iff.mp h
  have hmat (i j : Fin 2) := NormalForm.pair_size_linear x y i j
  simp only [NormalForm.pair, if_neg h] at hmat
  have hs := signed_spec w _ _ _ (coeff_left x y) (hmat 0 0)
  have ht := signed_spec w _ _ _ (coeff_right x y) (hmat 1 0)
  have hp := signed_spec w _ _ _ (quotient x g (Int.gcd_dvd_left x y)) (hmat 1 1)
  have hq := signed_spec w _ _ _ (opposite y g (Int.gcd_dvd_right x y)) (hmat 0 1)
  change finish w _ _ (word w x.natAbs) (word w y.natAbs) (word w g) = _
  simp only [finish, decode_word w _ ex, decode_word w _ ey, Int.toNat_natCast,
    hf, Option.bind_eq_bind, Option.bind_some, WordDivision.execution w _ g hx (gcd_width x y) hg,
    WordDivision.execution w _ g hy (gcd_width x y) hg, hs, ht, hp, hq, NormalForm.pair, if_neg h]
  rfl

def run (x y : ℤ) : Option (Mat × ℕ) := do
  let w := width x y
  let (a, u, t) ← WordMagnitude.run (word w x)
  let (b, v, s) ← WordMagnitude.run (word w y)
  let (g, r) ← WordGcd.run u v
  let (zero, z) ← WordZero.test g
  if zero then return (1, t + s + r + z)
  let (M, k) ← finish w a b u v g
  return (M, t + s + r + z + k)

def base (w a b : ℕ) :=
  WordMagnitude.cost w + WordMagnitude.cost w + WordGcd.cost w a b + (w+3)

def cost (x y : ℤ) :=
  let w := width x y
  base w x.natAbs y.natAbs +
    if x = 0 ∧ y = 0 then 0 else
    rest w (WordBezout.cost (WordBezout.width x.natAbs y.natAbs) x.natAbs y.natAbs)

theorem execution (x y : ℤ) : run x y = some (NormalForm.pair x y, cost x y) := by
  have hx : EncodingSize.integer x ≤ width x y := Nat.le_add_right _ _
  have hy : EncodingSize.integer y ≤ width x y := Nat.le_add_left _ _
  have ax := hx
  have ay := hy
  rw [EncodingSize.integer_eq] at ax ay
  have hg := WordGcd.execution _ _ _ ax ay
  rw [← Int.gcd_eq_natAbs] at hg
  simp only [run, WordMagnitude.execution _ _ hx, WordMagnitude.execution _ _ hy,
    Option.bind_eq_bind, Option.bind_some, hg, WordZero.execution _ _ (gcd_width x y),
    decide_eq_true_eq, Int.gcd_eq_zero_iff, cost]
  by_cases h : x = 0 ∧ y = 0
  · simp only [if_pos h, NormalForm.pair, Nat.add_zero]
    rfl
  · simp only [if_neg h, finish_spec x y (WordBezout.execution _ _) h, Option.bind_some]
    rfl

noncomputable def bound : Polynomial ℕ :=
  let neg := 2*X+2
  let mag := neg + (X+3)
  mag + mag + WordGcd.limit + (X+3) + (WordBezout.limit + WordGcd.division +
    WordGcd.division + neg + neg + neg + neg)

theorem cost_le (x y : ℤ) : cost x y ≤ bound.eval (width x y) := by
  let w := width x y
  have hy : y.natAbs.size + 1 ≤ w := by simp [w, width, EncodingSize.integer_eq]
  have hx : x.natAbs.size ≤ w := by simp [w, width, EncodingSize.integer_eq]; omega
  have he : WordBezout.width x.natAbs y.natAbs = width x y := by
    simp only [WordBezout.width, width, EncodingSize.integer_eq]
    omega
  simp only [cost, he, bound, eval_add, eval_mul, eval_X, eval_ofNat,
    WordGcd.division_eval, base, WordMagnitude.cost, WordMagnitude.negCost]
  refine Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (WordGcd.bound_word _ _ _ hy) _) _) ?_
  split
  · exact Nat.zero_le _
  · unfold rest
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (WordBezout.bounded _ _ _ hx) _) _) _) _) _) _

theorem certified : ∃ p : Polynomial ℕ, ∀ x y : ℤ, ∃ t,
    run x y = some (NormalForm.pair x y, t) ∧
    t ≤ p.eval (EncodingSize.integer x + EncodingSize.integer y) :=
  ⟨bound, fun x y ↦ ⟨_, execution x y, cost_le x y⟩⟩

end FlatnessBits.PairWords
