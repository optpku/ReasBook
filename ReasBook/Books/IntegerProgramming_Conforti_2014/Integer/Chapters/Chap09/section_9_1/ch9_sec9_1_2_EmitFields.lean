/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordReduce
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitNatural

/-! Output from the three reduced fields. The subtotal includes all output
instructions and excludes host concatenation of the three bit lists. -/
namespace FlatnessBits.EmitFields

def signCode : Program := [.pop false 3 1 2, .emit false 3, .emit true 3, .halt]

private theorem sign_spec (b : Bool) :
    FlatnessBits.run signCode [b] 3 = some ([b], 3) := by cases b <;> rfl

def run (f : WordReduce.Fields) : Option (Bits × ℕ) := do
  let (s, t) ← FlatnessBits.run signCode [f.negative] 3
  let (p, u) ← EmitNatural.emit f.top
  let (q, v) ← EmitNatural.emit f.bottom
  return (s ++ p ++ q, t + u + v)

def cost (w : ℕ) (a : ℤ) (d : ℕ) :=
  3 + EmitNatural.cost w (a.natAbs / Nat.gcd a.natAbs d) +
    EmitNatural.cost w (d / Nat.gcd a.natAbs d)

private theorem encoding (a : ℤ) (d : ℕ) (hp : d ≠ 0) :
    rational (Rat.divInt a d) = [decide (a < 0)] ++
      natural (a.natAbs / Nat.gcd a.natAbs d) ++ natural (d / Nat.gcd a.natAbs d) := by
  obtain ⟨hn, hd, _⟩ := ReducedPair.fields a d hp
  rw [← ReducedPair.correct a d hp, rational, integer, hn, hd]
  by_cases ha : a < 0
  · have hpos : 0 < a.natAbs / Nat.gcd a.natAbs d :=
      Nat.div_pos (Nat.gcd_le_left d (by omega)) (Nat.gcd_pos_of_pos_right _ (by omega))
    simp [ha, hpos, -Int.natCast_ediv]
  · simp [ha, -Int.natCast_ediv]

private theorem fits (w : ℕ) (a : ℤ) (d : ℕ) (ha : EncodingSize.integer a ≤ w)
    (hd : d.size + 1 ≤ w) :
    (a.natAbs / Nat.gcd a.natAbs d).size ≤ w ∧ (d / Nat.gcd a.natAbs d).size ≤ w := by
  rw [EncodingSize.integer_eq] at ha
  exact ⟨(Nat.size_le_size (Nat.div_le_self _ _)).trans (by omega),
    (Nat.size_le_size (Nat.div_le_self _ _)).trans (by omega)⟩

theorem execution (w : ℕ) (a : ℤ) (d : ℕ) (ha : EncodingSize.integer a ≤ w)
    (hd : d.size + 1 ≤ w) (hp : d ≠ 0) :
    run (WordReduce.raw w a d) = some (rational (Rat.divInt a d), cost w a d) := by
  obtain ⟨hn, hq⟩ := fits w a d ha hd
  simp only [run, WordReduce.raw, sign_spec, EmitNatural.execution w _ hn,
    EmitNatural.execution w _ hq, Option.bind_eq_bind, Option.bind_some, encoding a d hp]
  rfl

theorem bound (w : ℕ) (a : ℤ) (d : ℕ) (ha : EncodingSize.integer a ≤ w)
    (hd : d.size + 1 ≤ w) (_hp : d ≠ 0) : cost w a d ≤ 30 * w + 30 := by
  obtain ⟨hn, hq⟩ := fits w a d ha hd
  have := EmitNatural.bound w _ hn
  have := EmitNatural.bound w _ hq
  unfold cost
  omega

end FlatnessBits.EmitFields
