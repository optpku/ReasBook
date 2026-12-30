/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowStream

/-! Determine the row count by consuming both payloads.  The header
program reads only a fixed number of clock bits. -/
namespace FlatnessBits.StreamPrefix
open Binary LiftPath QueueLayout QueueUnpack
open QueueBlocks (data)

def read (n : ℕ) (ticks xs : Bits) : Option (Bits × QueuePrefix.Rows n × ℕ) := do
  let (ys, z, t) ← RowHeader.read ticks.length xs
  let (a, y, i) ← payload z
  let (b, _, j) ← payload y
  let (s, v) ← RowStream.read n a b
  return (ys, s, t + i + j + v)

theorem occupied (qs : List ℚ) : 3 * qs.length ≤ (data qs).length := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    change _ ≤ (rational q ++ data qs).length
    rw [List.length_cons, List.length_append, rational, integer, List.length_append,
      List.length_cons, natural_length, natural_length]
    omega

/-- The two termination tests cost six instructions. Each nonempty right
hand side adds four. Skipping both dimension fields saves one instruction
per bit and three further instructions on the live header. -/
theorem measured {ticks ys : Bits} (hw : ys.length = ticks.length) (s : SystemReader.Input) :
    ∃ p t, t + s.m.size + s.n.size = p + 4 * s.m + 3 ∧ 2 * t ≤ 3 * p ∧
      ∀ tail, QueuePrefix.read s.n ticks (output ys s tail) =
          some (ys, QueuePrefix.matrix s, p) ∧
        read s.n ticks (output ys s tail) = some (ys, QueuePrefix.matrix s, t) := by
  let a := data (entries s)
  let b := data (rhs s)
  obtain ⟨v, w, hv, hw', hs⟩ := RowStream.measured s
  let h := 3 * (QueueHeader.output ys s.m).length + 2 + (3 * s.n.size + 2)
  let i := 3 * a.length + 2
  let j := 3 * b.length + 2
  have hb : 3 * s.m ≤ b.length := by
    simpa only [(shape s).2] using occupied (rhs s)
  refine ⟨h + i + j + v + w, RowHeader.charge ys s.m s.n + i + j + (v + w + (4 * s.m + 6)),
    ?_, ?_, ?_⟩
  · simp only [h, RowHeader.charge, QueueHeader.output, List.length_cons, List.length_append,
      List.length_nil, Nat.size_eq_bits_len]
    omega
  · simp only [h, i, j, RowHeader.charge, QueueHeader.output, List.length_cons,
      List.length_append, List.length_nil, Nat.size_eq_bits_len]
    omega
  · intro tail
    constructor
    · simp only [output, QueuePair.header, QueueBlocks.output, List.append_assoc, QueuePrefix.read]
      rw [header hw]
      simp only [Option.bind_eq_bind, Option.bind_some, FramePair.natural_frame, raw,
        Nat.size_eq_bits_len, hv, hw', h]
      rfl
    · rw [output, read, ← hw, RowHeader.reads]
      simp only [QueueBlocks.output, Option.bind_eq_bind, Option.bind_some, raw, hs, Option.pure_def]
      rfl

end FlatnessBits.StreamPrefix
