/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowFront

/-! Evaluate the first pass of the queue reader without measuring its suffix.
On a live record the final halt charged by scan pays for the halt after
the two field skips. The path lengths are indexed by the dimensions. -/
namespace FlatnessBits.WireCursor
open QueueLocate QueueLayout ReadSystem Binary LiftPath

def locate : Bits → Option (Bits × Bits × ℕ)
  | true :: true :: false :: rest => some ([], rest, 4)
  | true :: false :: xs => do
    let (s, t) ← RowFront.skip xs 3
    let (tag, z, u) ← RowDigits.scan s [true] t
    let (v, w) ← RowFront.skip z u
    let (tail, j) ← RowFront.skip v w
    return (tag, tail, j)
  | _ => none

theorem locate_word (x y a b tail : Bits) :
    locate (word x y a b tail) = some (true :: y, tail, ticks x y a b) := by
  have hs (rest : Bits) (t : ℕ) :
      RowDigits.scan (frame y ++ rest) [true] t =
        some (true :: y, rest, 3 * y.length + 2 + t) := by
    rw [RowDigits.execution _ _ _ (2 * (frame y ++ rest).length) le_rfl,
      ResidualFrame.payload _ _ _ _ (by rw [List.length_append, SystemFrames.frame_length]; omega)]
    rfl
  rw [QueueLocate.word, frame, List.cons_append, List.cons_append, locate]
  simp only [RowFront.skip_frame, Option.bind_eq_bind, Option.bind_some, hs, Option.pure_def,
    ticks, SystemFrames.frame_length]
  congr 3
  omega

def path (n : ℕ) : (k : ℕ) → Parser (LiftPath.Path n k)
  | 0 => fun xs ↦ if h : n = 0 then some (h ▸ (Path.stop : LiftPath.Path n n), xs, 0) else none
  | k+1 => fun xs ↦
    if h : n = k+1 then some (h ▸ (Path.stop : LiftPath.Path n n), xs, 0)
    else do
      let (d, ys, t) ← many (many RowDigits.signed k) (k + 1) xs
      let (o, zs, u) ← many RowDigits.signed (k + 1) ys
      let (p, bs, v) ← path n k zs
      return (.step (Matrix.of d) o p, bs, t + u + v)

theorem path_eq (n k : ℕ) : path n k = ResidualPath.parse n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, ResidualPath.parse, RowDigits.signed_eq, ih]

def ellipsoid : Parser (Option Bits)
  | [] => none
  | b :: xs => do
    let (s :: ds, ys, t) ← RowDigits.scan xs [b] 2 | none
    return (if s then some ds else none, ys, t)

theorem ellipsoid_eq : ellipsoid = ResidualFrame.parse := by
  funext xs
  cases xs with
  | nil => rfl
  | cons b xs =>
    rw [ellipsoid, ResidualFrame.parse, List.length_cons, Nat.mul_succ,
      RowDigits.execution xs [b] 2 (2 * xs.length) le_rfl]
    have he : ReadDigits.trace ReadDigits.code (2 * xs.length + 2) ⟨0,b :: xs,[],[]⟩ =
        RowDigits.plus 1 (RowDigits.plus 1
          (ReadDigits.trace ReadDigits.code (2 * xs.length) ⟨3,xs,[],[b]⟩)) := by
      cases b <;> rfl
    rw [he]
    rcases ReadDigits.trace ReadDigits.code (2 * xs.length) ⟨3,xs,[],[b]⟩ with
      _ | ⟨ds,ys,t⟩ <;> rfl

def read (k : ℕ) (xs : Bits) : Option (Option (View k × Bits) × ℕ) := do
  let (tag, rest, t) ← locate xs
  match tag with
  | [] => return (none, t)
  | false :: _ => none
  | true :: ds =>
    let (n, d) ← QueueDimension.decode k ds
    let (p, zs, u) ← path n k rest
    let (e, tail, v) ← ellipsoid zs
    return (some (⟨n, p, e⟩, tail), t + u + v + d)

theorem terminal (k : ℕ) : read k (frame [true]) = some (none, 4) := by rfl

theorem live {k : ℕ} (r : Residual k) (ys tail : Bits) :
    read k (output ys r.s (suffixOf r tail)) =
      QueueCursor.read k (output ys r.s (suffixOf r tail)) := by
  rw [layout, read, QueueCursor.read, locate_word, (scan _ _ _ _ _).1]
  simp only [path_eq, ellipsoid_eq, Option.bind_eq_bind, Option.bind_some]

end FlatnessBits.WireCursor
