/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordGcd
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_RestoreSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_NormalForm

/-! Magnitudes and gcds of the coefficients of an integer row. Each
iteration passes the word returned by its tail directly to WordGcd.
The subtotal counts the executed magnitude and gcd instructions.
Input formatting, host traversal and final decoding are external. -/
namespace FlatnessBits.RowGcd
open Binary Polynomial EncodingSize

def fold (w : ℕ) : {n : ℕ} → (Fin n → ℤ) → Option (Bits × ℕ)
  | 0, _ => do
    let (_, ys, t) ← WordMagnitude.run (word w 0)
    return (ys, t)
  | _ + 1, d => do
    let (ys, t) ← fold w (Fin.tail d)
    let (_, xs, u) ← WordMagnitude.run (word w (d 0))
    let (zs, v) ← WordGcd.run xs ys
    return (zs, t + u + v)

def run {n : ℕ} (d : Fin n → ℤ) : Option (ℕ × ℕ) := do
  let (ys, t) ← fold (integerVector d + 1) d
  return ((decode ys).toNat, t)

variable {n : ℕ}

theorem cons (d : Fin (n + 1) → ℤ) :
    (coefficientGcd d).natAbs =
      Nat.gcd (d 0).natAbs (coefficientGcd (Fin.tail d)).natAbs := by
  have h := coefficientGcd_cons (d 0) (Fin.tail d)
  rw [Fin.cons_self_tail] at h
  rw [h, Int.natAbs_natCast]
  rfl

theorem tail_le (d : Fin (n + 1) → ℤ) :
    integerVector (Fin.tail d) ≤ integerVector d := by
  rw [integerVector_eq_sum d, Fin.sum_univ_succ]
  exact Nat.le_add_left _ _

theorem size (d : Fin n → ℤ) : (coefficientGcd d).natAbs.size ≤ integerVector d := by
  induction n with
  | zero => simp [coefficientGcd]
  | succ n ih =>
    rw [cons]
    by_cases hz : (d 0).natAbs = 0
    · rw [hz, Nat.gcd_zero_left]
      exact (ih (Fin.tail d)).trans (tail_le d)
    · have he := RestoreSize.entry_size d 0
      rw [integer_eq] at he
      exact (Nat.size_le_size (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hz))).trans (by omega)

theorem execution (w : ℕ) (d : Fin n → ℤ) (h : integerVector d + 1 ≤ w) :
    ∃ t, fold w d = some (word w ((coefficientGcd d).natAbs : ℤ), t) ∧
      t ≤ (n + 1) * (WordMagnitude.cost w + WordGcd.limit.eval w) := by
  induction n with
  | zero =>
    have he : EncodingSize.integer 0 ≤ w := by rw [integer_eq]; simp; omega
    refine ⟨WordMagnitude.cost w, ?_, by simpa using
      (Nat.le_add_right (WordMagnitude.cost w) (WordGcd.limit.eval w))⟩
    simp [fold, WordMagnitude.execution w 0 he, coefficientGcd]
  | succ n ih =>
    have ht := Nat.add_le_add_right (tail_le d) 1 |>.trans h
    obtain ⟨t, et, bt⟩ := ih (Fin.tail d) ht
    have hd : EncodingSize.integer (d 0) ≤ w := (RestoreSize.entry_size d 0).trans (by omega)
    have ha := hd
    rw [integer_eq] at ha
    have hb := (Nat.add_le_add_right (size (Fin.tail d)) 1).trans ht
    let b := (coefficientGcd (Fin.tail d)).natAbs
    refine ⟨t + WordMagnitude.cost w + WordGcd.cost w (d 0).natAbs b, ?_, ?_⟩
    · rw [fold, cons]
      simp only [et, WordMagnitude.execution w (d 0) hd, Option.bind_eq_bind, Option.bind_some,
        WordGcd.execution w (d 0).natAbs (coefficientGcd (Fin.tail d)).natAbs ha hb]
      rfl
    · rw [Nat.succ_mul, Nat.add_assoc t]
      exact Nat.add_le_add bt (Nat.add_le_add_left (WordGcd.bound_word w _ b hb) _)

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (d : Fin n → ℤ), ∃ t,
    run d = some ((coefficientGcd d).natAbs, t) ∧ t ≤ p.eval (integerVector d) := by
  obtain ⟨p, hp⟩ := WordMagnitude.polynomial
  refine ⟨(X + 1) * ((p + WordGcd.limit).comp (X + 1)), ?_⟩
  intro n d
  let w := integerVector d + 1
  obtain ⟨t, he, hb⟩ := execution w d le_rfl
  have hw : EncodingSize.integer ((coefficientGcd d).natAbs : ℤ) ≤ w := by
    rw [integer_eq, Int.natAbs_natCast]
    exact Nat.add_le_add_right (size d) 1
  refine ⟨t, ?_, hb.trans ?_⟩
  · unfold run
    rw [he]
    simp only [Option.bind_eq_bind, Option.bind_some, decode_word w _ hw, Int.toNat_natCast]
    rfl
  · rw [eval_mul, eval_comp, eval_add, eval_add, eval_X, eval_one]
    exact Nat.mul_le_mul (Nat.add_le_add_right (RestoreSize.dimension_le d) 1)
      (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (hp w)) _)

end FlatnessBits.RowGcd
