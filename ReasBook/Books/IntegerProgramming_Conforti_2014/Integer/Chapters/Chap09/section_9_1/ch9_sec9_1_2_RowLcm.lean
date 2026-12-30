/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowEuclid

namespace FlatnessBits.RowLcm
open Binary BitRoutine RowArithmetic RowDigit Stream
attribute [local irreducible] RowDivide.quot RowEuclid.routine
variable {n : ℕ} {x : Bits} {a b : BitRoutine} {u v : ℕ}

def lcm (a b : BitRoutine) :=
  (combine (mul a b) ((combine a b).seq RowEuclid.routine)).seq RowDivide.quot

theorem least (ha : a.Emits x (integer u)) (hb : b.Emits x (integer v)) (hv : v ≠ 0) :
    (lcm a b).Emits x (integer (Nat.lcm u v)) := by
  have h := multiplied ha hb
  rw [← Nat.cast_mul] at h
  have hg := chain (paired ha hb) (RowEuclid.gcd _ _)
  exact chain (paired h hg) (RowDivide.quotient _ _
    (Nat.gcd_pos_of_pos_right u (Nat.pos_of_ne_zero hv)).ne')

def copyQ := copyBit ⊙ₛ copyNat ⊙ₛ copyNat
def front := small copyQ
def rest (n : ℕ) := small (skipQ ⊙ₛ repeatB copyQ n)

theorem copy (q : ℚ) : Reads copyQ (rational q) (rational q) := by
  simpa [rational,integer,copyQ] using
    (copy_bit (decide (q.num < 0))).seq ((copy_nat q.num.natAbs).seq (copy_nat q.den))

theorem split (v : Fin (n+1) → ℚ) :
    rationals v = rational (v 0) ++ rationals (Fin.tail v) := by
  rw [rationals,List.ofFn_succ,List.flatMap_cons]
  rfl

theorem first (v : Fin (n+1) → ℚ) : front.Emits (rationals v) (rational (v 0)) := by
  rw [split]
  refine ⟨_,run_mono ((copy _).exact_run _) ?_⟩
  change _ ≤ 2 * (_ ++ _ : Bits).length + 2
  rw [List.length_append]
  omega

theorem remaining (v : Fin (n+1) → ℚ) :
    (rest n).Emits (rationals v) (rationals (Fin.tail v)) := by
  rw [split]
  apply reads
  · have he := (skip_q (v 0)).seq (mapReads copy (List.ofFn (Fin.tail v)))
    simpa only [List.length_ofFn,List.nil_append,rationals] using he
  · rw [List.length_append]
    omega

def common : ℕ → BitRoutine
  | 0 => constInt 1
  | n+1 => lcm (front.seq den) ((rest n).seq (common n))

theorem emits (v : Fin n → ℚ) :
    (common n).Emits (rationals v) (integer (rational_vector_common_denominator v)) := by
  induction n with
  | zero =>
    simp only [common,rational_vector_common_denominator,Finset.univ_eq_empty,Finset.lcm_empty,
      Nat.cast_one]
    exact constant _ _
  | succ n ih =>
    rw [common,RowScale.cons]
    exact least (chain (first v) (denominator _)) (chain (remaining v) (ih _))
      (RowScale.bounds (Fin.tail v)).1

end FlatnessBits.RowLcm
