/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueCursor

/-! The direction branch already has the column count and the substitution
path. Only read the header and system fields. Consume the dimension frame
as bits without assembling another natural number. -/
namespace FlatnessBits.QueuePrefix
open LiftPath QueueLayout ReadSystem QueueUnpack
open QueueBlocks (data)

abbrev Rows (n : ℕ) := Σ m, Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)

def read (n : ℕ) (ticks xs : Bits) : Option (Bits × Rows n × ℕ) := do
  let (some (ys, m, y), t) ← QueueFront.decode ticks (payload xs) | none
  let (_, z, u) ← payload y
  let (a, s, i) ← payload z
  let (b, _, j) ← payload s
  let (rows, [], v) ← many (many ReducedInput.fraction n) m a | none
  let (rhs, [], w) ← many ReducedInput.fraction m b | none
  return (ys, ⟨m, Matrix.of rows, rhs⟩, t + u + i + j + v + w)

def matrix (s : SystemReader.Input) : Rows s.n := ⟨s.m, s.A, s.b⟩

theorem measured {k : ℕ} {ticks ys : Bits} (hw : ys.length = ticks.length)
    (r : Residual k) :
    ∃ p l, ∀ tail,
      let z := output ys r.s (suffixOf r tail)
      read r.s.n ticks z = some (ys, matrix r.s, p) ∧
      ResidualPath.parse r.s.n k (suffixOf r tail) =
        some (r.path, ResidualFrame.pack r.ellipsoid ++ tail, l) ∧
      QueueUnpack.read k ticks z = some (some (ys, r, tail),
        p + l + (3 * r.ellipsoid.elim 0 List.length + 4)) := by
  obtain ⟨v, hv, _⟩ := rows r.s
  obtain ⟨w, hw', _⟩ := vectors r.s.m r.s.b []
  rw [List.append_nil] at hw'
  change many ReducedInput.fraction r.s.m (data (rhs r.s)) = _ at hw'
  obtain ⟨l, hl⟩ := QueueTransfer.path_read _ _ r.path
  refine ⟨3 * (QueueHeader.output ys r.s.m).length + 2 + (3 * r.s.n.size + 2) +
    (3 * (data (entries r.s)).length + 2) + (3 * (data (rhs r.s)).length + 2) +
    v + w, l, ?_⟩
  intro tail z
  refine ⟨?_, hl _, ?_⟩
  · simp only [z, output, QueuePair.header, QueueBlocks.output, List.append_assoc, read]
    rw [header hw]
    simp only [Option.bind_eq_bind, Option.bind_some, FramePair.natural_frame, raw,
      Nat.size_eq_bits_len, hv, hw']
    rfl
  · simp only [z, output, QueuePair.header, QueueBlocks.output, suffixOf, List.append_assoc,
      QueueUnpack.read]
    rw [header hw]
    simp only [Option.bind_eq_bind, Option.bind_some, ReadDigits.nat_spec, raw,
      hv, hw', hl, ResidualFrame.exact]
    rfl

end FlatnessBits.QueuePrefix
