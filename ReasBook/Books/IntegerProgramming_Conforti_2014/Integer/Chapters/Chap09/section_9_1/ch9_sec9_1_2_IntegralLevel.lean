/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedLayer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InputEquality

/-! A canonical rational already contains the candidate numerator. Compare
its unsigned denominator word with the encoding of one. In particular no
floor is computed, even when the projected level is negative. -/
namespace FlatnessBits.IntegralLevel
open Binary

def check (l : ℚ) := InputEquality.check (word l.den.size l.den) [true]

theorem singleton (l : ℚ) : word l.den.size l.den = [true] ↔ l.den = 1 := by
  constructor
  · intro h
    have hw := congrArg List.length h
    rw [word_length, List.length_singleton] at hw
    have ht := Nat.lt_size_self l.den
    rw [hw] at ht
    have := l.den_pos
    omega
  · intro h
    rw [h]
    rfl

theorem linear (l : ℚ) : ∃ t, check l = some (decide (l.den = 1), t) ∧
    t ≤ 10 * EncodingSize.rational l + 9 := by
  obtain ⟨t, ht, hb⟩ := InputEquality.linear (word l.den.size l.den) [true]
  refine ⟨t, ?_, ?_⟩
  · simpa only [check, singleton] using ht
  · rw [word_length] at hb
    rw [EncodingSize.rational_eq]
    omega

variable {n : ℕ} (d : Fin (n + 1) → ℤ) (l : ℚ)

theorem fractional (h : l.den ≠ 1) : FixedLayer.level d l = none := by
  cases he : FixedLayer.level d l with
  | none => rfl
  | some j =>
    obtain ⟨h₁,h₂⟩ := Levels.mem_levels.mp ((FixedLayer.level_spec d l).mp he).1
    exact (h (by rw [le_antisymm h₁ h₂, Rat.den_intCast])).elim

theorem integral (h : l.den = 1) :
    FixedLayer.level d l =
      if ((coefficientGcd d).natAbs : ℤ) ∣ l.num then some l.num else none := by
  have he := (Rat.den_eq_one_iff l).mp h
  have hf : ⌊l⌋ = l.num := by
    calc
      ⌊l⌋ = ⌊(l.num : ℚ)⌋ := congrArg Int.floor he.symm
      _ = l.num := Int.floor_intCast _
  simp only [FixedLayer.level, hf, he, true_and, Int.natAbs_dvd]

end FlatnessBits.IntegralLevel
