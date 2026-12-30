/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackStop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionOps
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitNatural

/-! No fuel computation at run time. The unsigned representation below
is only used in the termination proof for arbitrary input words. -/
namespace FlatnessBits.StackWords
open Binary StackStop

theorem represented (xs : Bits) :
    ∃ a : ℕ, a.size ≤ xs.length ∧ word xs.length a = xs := by
  induction xs with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons b bs ih =>
    obtain ⟨a, ha, hw⟩ := ih
    refine ⟨Nat.bit b a, ?_, ?_⟩
    · by_cases hz : Nat.bit b a = 0
      · simp [hz]
      rw [Nat.size_bit hz, List.length_cons]
      exact Nat.succ_le_succ ha
    · have lo : low (Nat.bit b a) = b := by cases b <;> simp [low, Nat.bit]
      have hi : (Nat.bit b a : ℤ) / 2 = a := by cases b <;> simp [Nat.bit]; omega
      rw [List.length_cons, word, lo, hi, hw]

theorem double_stops (x : Bits) : Stops doubleCode { left := x } := by
  obtain ⟨a, _, h⟩ := represented x
  have hr := double_word x.length a
  rw [h] at hr
  exact (simulate hr).1

def shift (x : Bits) := StackStop.run doubleCode x (double_stops x)

theorem shift_word (w : ℕ) (x : ℤ) :
    shift (word w x) = some (word w (2 * x), doubleCost w) :=
  agrees _ (double_word w x)

theorem emit_stops (x : Bits) : Stops EmitNatural.code { left := x } := by
  obtain ⟨a, ha, h⟩ := represented x
  have hr := EmitNatural.execution _ _ ha
  rw [h] at hr
  exact (simulate hr).1

def emit (x : Bits) := StackStop.run EmitNatural.code x (emit_stops x)

theorem emit_eq (x : Bits) : emit x = EmitNatural.emit x := by
  obtain ⟨a, ha, h⟩ := represented x
  have hr := EmitNatural.execution _ _ ha
  rw [h] at hr
  exact (agrees _ hr).trans hr.symm

theorem sign_stops (x : Bits) : Stops SignBit.code { left := x } := by
  suffices ∀ b : Bool, Stops SignBit.code ⟨if b then 1 else 0, x, [], []⟩ from this false
  induction x with
  | nil =>
    intro b
    cases b <;> exact before rfl (before rfl (last rfl))
  | cons a xs ih =>
    intro b
    cases b <;> cases a
    · exact before rfl (ih false)
    · exact before rfl (ih true)
    · exact before rfl (ih false)
    · exact before rfl (ih true)

def sign (x : Bits) := StackStop.run SignBit.code x (sign_stops x)

theorem sign_word (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    sign (word w z) = some ([decide (0 ≤ z)], w + 3) :=
  agrees _ (SignBit.test_word w z h)

theorem load_stops (w : ℕ) (z : ℤ) :
    Stops WordReader.code { left := WordReader.input w z } := by
  have h := WordReader.exact_execution (max w z.natAbs.size) z (le_max_right _ _)
  have eq : WordReader.input (max w z.natAbs.size) z = WordReader.input w z := by
    unfold WordReader.input
    rw [show max w z.natAbs.size - z.natAbs.size = w - z.natAbs.size by omega]
  rw [eq] at h
  exact (simulate h).1

def load (w : ℕ) (z : ℤ) :=
  if z.natAbs.size ≤ w then
    StackStop.run WordReader.code (WordReader.input w z) (load_stops w z)
  else none

theorem load_spec (w : ℕ) (z : ℤ) (h : z.natAbs.size ≤ w) :
    load w z = some (word w z, FractionOps.loadCost w z) := by
  rw [load, if_pos h]
  exact agrees _ (WordReader.exact_execution w z h)

theorem load_eq (w : ℕ) (z : ℤ) : load w z = FractionOps.load w z := by
  by_cases h : z.natAbs.size ≤ w
  · rw [load_spec w z h, FractionOps.load_spec w z h]
  rw [load, if_neg h]
  cases he : FractionOps.load w z with
  | none => rfl
  | some p =>
    obtain ⟨out, t⟩ := p
    have ht := (cost_bounds he).2.1
    have hw := WordReader.exact_execution z.natAbs.size z le_rfl
    have hw' : WordReader.input z.natAbs.size z = WordReader.input w z := by
      unfold WordReader.input
      rw [Nat.sub_self, Nat.sub_eq_zero_of_le (by omega : w ≤ z.natAbs.size)]
    rw [hw'] at hw
    have hc := (Prod.mk.inj (run_unique he hw)).2
    unfold WordReader.budget at ht
    omega

end FlatnessBits.StackWords
