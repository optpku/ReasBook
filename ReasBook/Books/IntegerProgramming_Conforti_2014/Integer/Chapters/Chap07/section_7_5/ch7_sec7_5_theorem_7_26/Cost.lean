/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_definition_1_12
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Bit charges for rational queries in §7.5. A padded schoolbook multiplication or
long division at width w costs w² bit cells. A scan, signed addition or comparison
costs w. Coordinates are read in sequence. Widths include a sign and a carry bit.
The dot product keeps unreduced fractions throughout the scan and normalizes once.
The normalization charge follows the Euclidean remainders, including zero numerators.
-/

namespace QueryBits

open EncodingSize
variable {n : ℕ}

def bound (s : ℕ) : ℕ := 100 * (s + 3)^4

theorem bound_mono : Monotone bound :=
  fun _ _ h ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

/-- Compare signed cross products. Two multiplications and three scans. -/
def lt (x y : ℚ) : Bool × ℕ :=
  let w := rational x + rational y + 2
  (decide (x.num * (y.den : ℤ) < y.num * (x.den : ℤ)), 2 * w^2 + 3 * w)

theorem lt_iff (x y : ℚ) : (lt x y).1 = true ↔ x < y := by
  simp only [lt, decide_eq_true_eq, Rat.lt_iff]

private lemma comparison_bound (s : ℕ) : 2 * (s + 2)^2 + 3 * (s + 2) ≤ bound s := by
  unfold bound
  nlinarith [Nat.zero_le (s^3), Nat.zero_le (s^4)]

theorem lt_cost_le (x y : ℚ) : (lt x y).2 ≤ bound (rational x + rational y) :=
  comparison_bound _

private lemma mul_bits (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

private lemma add_bits (a b : ℤ) (k : ℕ)
    (ha : a.natAbs.size ≤ k) (hb : b.natAbs.size ≤ k) :
    (a + b).natAbs.size ≤ k + 1 := by
  have hab := Int.natAbs_add_le a b
  rw [Nat.size_le] at ha hb ⊢
  rw [pow_succ]
  omega

/-- Number of long divisions in Euclid's algorithm. -/
private def divisions (a b : ℕ) : ℕ :=
  if hb : b = 0 then 0 else divisions b (a % b) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

private lemma divisions_le (a b : ℕ) (h : b ≤ a) :
    divisions a b ≤ a.size + b.size := by
  rw [divisions]
  split
  · omega
  next hb =>
    have hb' := Nat.pos_of_ne_zero hb
    have hr := Nat.mod_lt a hb'
    have ih := divisions_le b (a % b) hr.le
    have hdiv := Nat.mul_le_mul_left b (Nat.div_pos h hb')
    have hrem := Nat.mod_add_div a b
    have hhalf : 2 * (a % b) < a := by omega
    have hbits : (a % b).size + 1 ≤ a.size := by
      have hsz := Nat.lt_size_self a
      cases hs : a.size with
      | zero => rw [hs, pow_zero] at hsz; omega
      | succ k =>
        rw [hs, pow_succ] at hsz
        exact Nat.succ_le_succ (Nat.size_le.mpr (by omega))
    omega
termination_by b

private structure Acc where
  num : ℤ
  den : ℕ
  pos : 0 < den
  cost : ℕ

private def Acc.width (r : Acc) := max r.num.natAbs.size r.den.size

private def Acc.value (r : Acc) : ℚ := (r.num : ℚ) / r.den

/-- Five multiplications, one signed addition, two input scans and one result scan. -/
private def step (x y : ℚ) (r : Acc) : Acc :=
  let d := x.den * y.den
  let w := rational x + rational y + r.width + 2
  ⟨x.num * y.num * (r.den : ℤ) + r.num * (d : ℤ),
    d * r.den, Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) r.pos,
    r.cost + (5 * w^2 + 4 * w)⟩

private lemma step_value (x y : ℚ) (r : Acc) :
    (step x y r).value = x * y + r.value := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
  have hr : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.pos.ne'
  simp only [Acc.value, step, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  conv_rhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  field_simp

private lemma step_width (x y : ℚ) (r : Acc) :
    (step x y r).width ≤ rational x + rational y + r.width := by
  have hn := mul_bits x.num.natAbs y.num.natAbs
  have hd := mul_bits x.den y.den
  have h₁ := mul_bits (x.num.natAbs * y.num.natAbs) r.den
  have h₂ := mul_bits r.num.natAbs (x.den * y.den)
  have h₃ := mul_bits (x.den * y.den) r.den
  simp only [step, Acc.width, rational_eq]
  apply max_le
  · apply le_trans (add_bits _ _ (x.num.natAbs.size + x.den.size +
        y.num.natAbs.size + y.den.size + r.width) ?_ ?_)
    all_goals simp only [Acc.width, Int.natAbs_mul, Int.natAbs_natCast]; omega
  · omega

private def accumulate : {n : ℕ} → (Fin n → ℚ) → (Fin n → ℚ) → Acc
  | 0, _, _ => ⟨0, 1, Nat.one_pos, 1⟩
  | _ + 1, a, b => step (a 0) (b 0) (accumulate (a ∘ Fin.succ) (b ∘ Fin.succ))

private lemma accumulate_value (a b : Fin n → ℚ) :
    (accumulate a b).value = ∑ i, a i * b i := by
  induction n with
  | zero => simp [accumulate, Acc.value]
  | succ n ih =>
    rw [accumulate, step_value, ih, Fin.sum_univ_succ]
    rfl

private lemma input_succ (a b : Fin (n+1) → ℚ) :
    rationalVector a + rationalVector b =
      rational (a 0) + rational (b 0) +
      (rationalVector (a ∘ Fin.succ) + rationalVector (b ∘ Fin.succ)) := by
  simp only [rationalVector, Fin.sum_univ_succ, Function.comp_apply]
  omega

private lemma accumulate_bounds (a b : Fin n → ℚ) :
    let s := rationalVector a + rationalVector b
    (accumulate a b).width ≤ s + 1 ∧
    (accumulate a b).cost ≤ 1 + s * (5 * (s + 3)^2 + 4 * (s + 3)) := by
  induction n with
  | zero => simp [accumulate, Acc.width]
  | succ n ih =>
    let x := a 0
    let y := b 0
    let A := a ∘ Fin.succ
    let B := b ∘ Fin.succ
    let t := rationalVector A + rationalVector B
    let s := rationalVector a + rationalVector b
    let r := accumulate A B
    have hs : s = rational x + rational y + t := input_succ a b
    have ht : t + 1 ≤ s := by rw [hs, rational_eq]; omega
    obtain ⟨hw, hc⟩ := ih A B
    change r.width ≤ t + 1 at hw
    change r.cost ≤ 1 + t * (5 * (t + 3)^2 + 4 * (t + 3)) at hc
    constructor
    · exact (step_width x y r).trans (show rational x + rational y + r.width ≤ s + 1 by omega)
    · let w := rational x + rational y + r.width + 2
      have hw' : w ≤ s + 3 := by unfold w; omega
      have hm : ∀ u : ℕ, u ≤ s + 3 → 5 * u^2 + 4 * u ≤ 5 * (s + 3)^2 + 4 * (s + 3) :=
        fun u h ↦ Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left h 2))
          (Nat.mul_le_mul_left 4 h)
      change r.cost + (5 * w^2 + 4 * w) ≤ 1 + s * (5 * (s + 3)^2 + 4 * (s + 3))
      apply le_trans (Nat.add_le_add hc (hm w hw'))
      apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) 1)
      rw [Nat.succ_mul t, ← add_assoc 1 (t * (5 * (s + 3)^2 + 4 * (s + 3)))]
      exact Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left t (hm (t + 3) (by omega))) _) _

/-- Sort the magnitudes for Euclid. Charge a comparison, the long divisions,
two exact quotients, and an output scan. -/
private def normalizeCost (r : Acc) : ℕ :=
  let w := r.width + 2
  let k := divisions (max r.num.natAbs r.den) (min r.num.natAbs r.den)
  (k + 2) * w^2 + 2 * w

private theorem normalize_le (r : Acc) (s : ℕ) (h : r.width ≤ s + 1) :
    normalizeCost r ≤ (2 * (s + 1) + 2) * (s + 3)^2 + 2 * (s + 3) := by
  have hmax : (max r.num.natAbs r.den).size ≤ s + 1 := by
    unfold Acc.width at h
    rcases le_total r.num.natAbs r.den with h' | h'
    · rw [max_eq_right h']; omega
    · rw [max_eq_left h']; omega
  have hmin := Nat.size_le_size (show min r.num.natAbs r.den ≤ max r.num.natAbs r.den from min_le_max)
  have hk := divisions_le _ _ (show min r.num.natAbs r.den ≤ max r.num.natAbs r.den from min_le_max)
  have hw : r.width + 2 ≤ s + 3 := by omega
  unfold normalizeCost
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hw 2))
    (Nat.mul_le_mul_left 2 hw)

/-- The result is a reduced rational, paired with its bit charge. -/
def dot (a b : Fin n → ℚ) : ℚ × ℕ :=
  let r := accumulate a b
  (Rat.normalize r.num r.den r.pos.ne', r.cost + normalizeCost r)

theorem dot_eq (a b : Fin n → ℚ) : (dot a b).1 = ∑ i, a i * b i := by
  rw [← accumulate_value]
  simp only [dot, Rat.normalize_eq_mkRat, Rat.mkRat_eq_divInt, Rat.divInt_eq_div,
    Int.cast_natCast, Acc.value]

theorem dot_size_le (a b : Fin n → ℚ) :
    rational (dot a b).1 ≤ 2 * (rationalVector a + rationalVector b) + 3 := by
  let r := accumulate a b
  have h : max r.num.natAbs.size r.den.size ≤ rationalVector a + rationalVector b + 1 :=
    (accumulate_bounds a b).1
  have hn := Nat.size_le_size (Int.natAbs_ediv_le_natAbs r.num (r.num.natAbs.gcd r.den : ℤ))
  have hd := Nat.size_le_size (Nat.div_le_self r.den (r.num.natAbs.gcd r.den))
  change rational (Rat.normalize r.num r.den r.pos.ne') ≤ _
  rw [rational_eq, Rat.num_normalize, Rat.den_normalize]
  omega

private theorem total_bound (s : ℕ) :
    1 + s * (5 * (s + 3)^2 + 4 * (s + 3)) +
      ((2 * (s + 1) + 2) * (s + 3)^2 + 2 * (s + 3)) ≤ bound s := by
  unfold bound
  nlinarith [Nat.zero_le (s^3), Nat.zero_le (s^4)]

theorem dot_cost_le (a b : Fin n → ℚ) :
    (dot a b).2 ≤ bound (rationalVector a + rationalVector b) := by
  obtain ⟨hw, hc⟩ := accumulate_bounds a b
  exact (Nat.add_le_add hc (normalize_le _ _ hw)).trans (total_bound _)

end QueryBits
