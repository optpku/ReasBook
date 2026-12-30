/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLocate

/-! Exact difference of two successful reader executions on the same wire.
Only the reader subtotal is compared. In particular, a direction triggers
both reads whereas a point only pays the second, smaller subtotal. -/
namespace FlatnessBits.QueueSavings
open LiftPath Binary QueueLayout ReadSystem QueueUnpack
open QueueBlocks (data)

theorem difference {k : ℕ} {clock ys : Bits} (hw : ys.length = clock.length)
    (r : Residual k) (tail : Bits) :
    let z := output ys r.s (suffixOf r tail)
    ∃ q v w,
      many (many ReducedInput.fraction r.s.n) r.s.m (data (entries r.s)) =
        some ((fun i ↦ r.s.A i), [], v) ∧
      many ReducedInput.fraction r.s.m (data (rhs r.s)) = some (r.s.b, [], w) ∧
      QueueLocate.probe k z = some (some (QueueLocate.view r), q) ∧
      QueueUnpack.read k clock z = some (some (ys, r, tail),
        q + (ys ++ [true] ++ r.s.m.bits).length + (data (entries r.s)).length +
          (data (rhs r.s)).length + v + w + 3) := by
  intro z
  let x := ys ++ [true] ++ r.s.m.bits
  let y := r.s.n.bits
  let a := data (entries r.s)
  let b := data (rhs r.s)
  have hf (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit c n h ih => rw [Nat.bits_append_bit n c h, List.foldr_cons, ih]
  obtain ⟨v, hv, _⟩ := rows r.s
  obtain ⟨w, hw', _⟩ := vectors r.s.m r.s.b []
  rw [List.append_nil] at hw'
  change many ReducedInput.fraction r.s.m (data (rhs r.s)) = _ at hw'
  obtain ⟨l, hl⟩ := QueueTransfer.path_read _ _ r.path
  refine ⟨QueueLocate.ticks x y a b + l + (3 * r.ellipsoid.elim 0 List.length + 4),
    v, w, hv, hw', ?_, ?_⟩
  · unfold z
    rw [QueueLocate.layout, QueueLocate.probe, (QueueLocate.scan x y a b (suffixOf r tail)).1]
    simp only [Option.bind_eq_bind, Option.bind_some, y, hf]
    simp only [QueueLocate.finish, suffixOf, hl, Option.bind_eq_bind, Option.bind_some,
      ResidualFrame.exact, Option.pure_def]
    rfl
  · simp only [z, output, QueuePair.header, QueueBlocks.output, suffixOf, List.append_assoc,
      QueueUnpack.read]
    rw [QueueUnpack.header hw]
    simp only [Option.bind_eq_bind, Option.bind_some, ReadDigits.nat_spec, raw,
      hv, hw', hl, ResidualFrame.exact, Option.pure_def]
    congr 2
    simp only [QueueLocate.ticks, SystemFrames.frame_length, Nat.size_eq_bits_len,
      x, y, a, b, QueueHeader.output, List.length_cons, List.length_append, List.length_nil]
    omega

end FlatnessBits.QueueSavings
