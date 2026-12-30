/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Signed

/-! Test every bit. State 1 consumes all remaining input even after the
first one. The final empty-stack probe, the emit and the halt cost three. -/
namespace FlatnessBits.WordZero
open Binary

def code : Program :=
  [.pop false 2 0 1, .pop false 3 1 1, .emit true 4, .emit false 4, .halt]

def test (xs : Bits) : Option (Bool × ℕ) := do
  let ([b],t) ← run code xs (xs.length + 3) | none
  return (b,t)

private def tick (r : Option (Bits × ℕ)) := do
  let (b,t) ← r
  return (b,t+1)

theorem scan (xs : Bits) (clear : Bool) :
    execute code (xs.length + 3) ⟨if clear then 0 else 1,xs,[],[]⟩ =
      some ([clear && xs.all (!·)],xs.length + 3) := by
  induction xs generalizing clear with
  | nil => cases clear <;> rfl
  | cons b xs ih =>
    have he : execute code ((b :: xs).length + 3) ⟨if clear then 0 else 1,b :: xs,[],[]⟩ =
        tick (execute code (xs.length + 3) ⟨if clear && !b then 0 else 1,xs,[],[]⟩) := by
      cases clear <;> cases b <;> rfl
    rw [he, ih, List.all_cons, Bool.and_assoc]
    rfl

theorem test_spec (xs : Bits) :
    test xs = some (xs.all (!·),xs.length + 3) := by
  have h : run code xs (xs.length + 3) = some ([xs.all (!·)],xs.length + 3) := by
    simpa only [Bool.true_and] using scan xs true
  rw [test,h]
  rfl

private theorem decode_zero (xs : Bits) (h : xs.all (!·) = true) : decode xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [decode, h.1, ih h.2]

theorem execution (w a : ℕ) (h : a.size + 1 ≤ w) :
    test (word w (a : ℤ)) = some (decide (a = 0), w + 3) := by
  have he : (word w (a : ℤ)).all (!·) = decide (a = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · intro ha
      have hd := decode_zero _ ha
      rw [decode_word _ _ (by simpa only [EncodingSize.integer_eq,Int.natAbs_natCast] using h)] at hd
      exact_mod_cast hd
    · rintro rfl
      clear h
      induction w with
      | zero => rfl
      | succ w ih => simpa [word,low] using ih
  rw [test_spec,he,word_length]

end FlatnessBits.WordZero
