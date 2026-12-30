/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueDimension
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SelectiveSearch

/-! Keep the tail at the end of the bounded dimension reader.  The same
path and ellipsoid can then be used on both certificate branches. -/
namespace FlatnessBits.QueueCursor
open LiftPath QueueLayout QueueLocate

def read (k : ℕ) (xs : Bits) : Option (Option (View k × Bits) × ℕ) := do
  let (tag, rest, t) ← QueueLocate.read xs
  match tag with
  | [] => return (none, t)
  | false :: _ => none
  | true :: ds =>
    let (n, d) ← QueueDimension.decode k ds
    let (p, zs, u) ← ResidualPath.parse n k rest
    let (e, tail, v) ← ResidualFrame.parse zs
    return (some (⟨n, p, e⟩, tail), t + u + v + d)

def charge (n : ℕ) := 3 * n.bits.length + 3

theorem terminal (k : ℕ) : read k (Binary.frame [true]) = some (none, 4) := by rfl

theorem bounded {k : ℕ} (r : Residual k) : charge r.s.n ≤ charge k := by
  unfold charge
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  have h := Nat.size_le_size (QueueDimension.bounded r.path)
  omega

theorem live {k : ℕ} (r : Residual k) (ys tail : Bits) :
    let z := output ys r.s (suffixOf r tail)
    ∃ q, QueueLocate.probe k z = some (some (view r), q) ∧
      QueueDimension.probe k z = some (some (view r), q + charge r.s.n) ∧
      read k z = some (some (view r, tail), q + charge r.s.n) := by
  intro z
  obtain ⟨q, hq, hd⟩ := QueueDimension.live r ys tail
  refine ⟨q, hq, hd, ?_⟩
  obtain ⟨l, hl⟩ := QueueTransfer.path_read _ _ r.path
  unfold z
  rw [layout, read, (scan _ _ _ _ _).1]
  rw [layout, QueueDimension.probe, (scan _ _ _ _ _).1] at hd
  simp only [Option.bind_eq_bind, Option.bind_some, QueueDimension.reads (QueueDimension.bounded r.path),
    finish, suffixOf, hl, ResidualFrame.exact, Option.pure_def] at hd ⊢
  have ht := (Prod.mk.inj (Option.some.inj hd)).2
  rw [charge, ht]
  rfl

end FlatnessBits.QueueCursor
