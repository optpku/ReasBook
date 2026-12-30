/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerReceipt

namespace FlatnessBits.LayerLimit
open FrameGate (Valid route restore_queue rank)
open TransferLoop (step legal decrease)
open FrontierWeight (weight)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- An integer upper bound for the textbook branching factor.
The exponent rounds the quarter up, using natural arithmetic. -/
def branches (n : ℕ) := n * (n + 1) * 2 ^ ((n * (n - 1) + 3) / 4) + 1

theorem majorant (n : ℕ) : ProjectedLayers.cap n ≤ branches (n + 1) := by
  apply Nat.ceil_le.mpr
  generalize n + 1 = m
  let a := m * (m - 1)
  let j := (a + 3) / 4
  have hj : a ≤ j * 4 := by unfold j; omega
  have h : (a : ℝ) / 4 ≤ j := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    exact_mod_cast hj
  have he : Real.rpow 2 ((a : ℝ) / 4) ≤ (2 : ℝ) ^ j := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  unfold branches flat_direction_bound
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at he ⊢
  unfold a at he
  rw [Nat.cast_mul] at he
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl

def allowance : ℕ → ℕ
  | 0 => 1
  | n + 1 => (branches (n + 1) + 1) * allowance n

theorem limit (k : ℕ) : weight k ≤ allowance k := by
  induction k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [FrontierWeight.weight, allowance]
    exact Nat.mul_le_mul (Nat.succ_le_succ (majorant n)) ih

/-- One unit of depth per gate dispatch, independently of the bit
instructions executed within the visit. No rank is evaluated. -/
def loop (k : ℕ) : ℕ → (xs : Bits) → Valid k xs → Option (Bits × ℕ)
  | 0, _, _ => none
  | f + 1, xs, h =>
    match e : route xs with
    | none => none
    | some (.inl bs, t) => some (bs, t)
    | some (.inr ys, i) =>
      let a := restore_queue h e
      match he : step (k := k) ⟨ys, a.1⟩ a.2.1 with
      | none => none
      | some (zs, u) => (loop k f zs (legal he)).map fun v ↦ (v.1, i + u + v.2)

theorem enough (f : ℕ) (xs : Bits) (h : Valid k xs) (hf : rank xs h < f) :
    loop k f xs h = TransferLoop.loop k xs h := by
  induction f generalizing xs with
  | zero => omega
  | succ f ih =>
    rw [loop, TransferLoop.loop]
    split
    · rename_i e; split <;> simp_all
    · rename_i e; split <;> simp_all
    · rename_i ys i e
      split
      · rename_i he
        split <;> rename_i eq <;> rw [e] at eq <;> cases eq
        split <;> rename_i eq <;> rw [he] at eq <;> cases eq
      · rename_i zs u he
        have hd := decrease h e he
        split <;> rename_i eq <;> rw [e] at eq <;> cases eq
        split <;> rename_i eq <;> rw [he] at eq <;> cases eq
        rw [ih zs (legal he) (by omega)]

end FlatnessBits.LayerLimit
