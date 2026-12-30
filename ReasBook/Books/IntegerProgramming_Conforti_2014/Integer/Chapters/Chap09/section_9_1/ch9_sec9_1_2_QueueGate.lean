/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLayout

/-! One program on the complete queue alphabet. The empty queue emits the
terminal frame. A live queue restores the inspected bit before entering
the system reader, without traversing the tail. -/
namespace FlatnessBits.QueueGate
open ProgramChain LiftPath QueueLayout

def pre : Program :=
  [.pop false 3 1 2, .push false false 7, .push false true 7,
   .emit true 4, .emit true 5, .emit false 6, .halt]

def guardQueue (a : BitRoutine) : BitRoutine where
  code := pre ++ a.code.map (shift pre.length)
  fuel := fun l ↦ a.fuel l + 5
  polynomial := by
    obtain ⟨p, h⟩ := a.polynomial
    exact ⟨p + 5, fun i ↦ by simp [h]⟩

theorem empty (a : BitRoutine) :
    run (guardQueue a).code [] ((guardQueue a).fuel 0) = some (Binary.frame [true], 5) := by
  apply run_mono (f := 5)
  · rfl
  · exact Nat.le_add_left _ _

theorem restore {a : BitRoutine} {xs out : Bits} {t f : ℕ} (hn : xs ≠ [])
    (h : run a.code xs f = some (out, t)) :
    run (guardQueue a).code xs (f + 2) = some (out, t + 2) := by
  cases xs with
  | nil => contradiction
  | cons b xs =>
    have hh : Steps (guardQueue a).code ⟨0, b :: xs, [], []⟩ ⟨7, b :: xs, [], []⟩ 2 := by
      cases b
      · exact step (i := .pop false 3 1 2) rfl rfl (step (i := .push false false 7) rfl rfl stop)
      · exact step (i := .pop false 3 1 2) rfl rfl (step (i := .push false true 7) rfl rfl stop)
    unfold run at h
    rw [← relocated pre] at h
    exact hh h

def view {k : ℕ} (ys : Bits) : List (Residual k) → Bits
  | [] => Binary.frame [true]
  | r :: rs => output ys r.s (suffixOf r (ResidualStorage.encode rs))

def machine (k : ℕ) := guardQueue (reader (QueueLimit.limit k).bits k)

theorem execution (k : ℕ) :
    ∃ (p : Polynomial ℕ) (ys : Bits), CounterBits.value ys + 1 = QueueLimit.limit k ∧
      ys.length = (QueueLimit.limit k).bits.length ∧ ∀ rs : List (Residual k),
        let xs := ResidualStorage.encode rs
        ∃ t, run (machine k).code xs (p.eval xs.length) = some (view ys rs, t) ∧
          (view ys rs).length < t ∧ t ≤ p.eval xs.length := by
  obtain ⟨p, ys, hv, hw, hr⟩ := certified k
  refine ⟨p + 5, ys, hv, hw, ?_⟩
  intro rs xs
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
  cases rs with
  | nil =>
    refine ⟨5, run_mono (show run (machine k).code [] 5 = some (Binary.frame [true], 5) from rfl)
      (Nat.le_add_left _ _), ?_, Nat.le_add_left _ _⟩
    change 3 < 5
    decide
  | cons r rs =>
    obtain ⟨t, ht, ho, hb⟩ := hr r (ResidualStorage.encode rs)
    have hg := restore (a := reader (QueueLimit.limit k).bits k) (ResidualStorage.nonempty r _) ht
    refine ⟨t + 2, run_mono hg (Nat.add_le_add (le_refl _) (by decide)), ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le ho (Nat.le_add_right _ _)
    · exact Nat.add_le_add hb (by decide)

end FlatnessBits.QueueGate
