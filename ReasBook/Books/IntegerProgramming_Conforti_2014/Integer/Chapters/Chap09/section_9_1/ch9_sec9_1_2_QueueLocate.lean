/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramedAgreement

/-! Read just the residual dimension and reach the start of the substitution
path in a framed record. No matrix or right-hand side value is decoded.
The halt retains the entire path, ellipsoid and remaining queue. -/
namespace FlatnessBits.QueueLocate
open Binary LiftPath QueueLayout ReadDigits

def code : Program :=
  [.pop false 15 15 1, .pop false 15 2 13, .emit true 3,
   .pop false 15 5 4, .pop false 15 3 3,
   .pop false 15 9 6, .pop false 15 7 8, .emit false 5, .emit true 5,
   .pop false 15 11 10, .pop false 15 9 9,
   .pop false 15 14 12, .pop false 15 11 11, .pop false 15 14 15, .halt]

private theorem skip {i j : ℕ} (hij : (i = 3 ∧ j = 5) ∨ (i = 9 ∧ j = 11) ∨ (i = 11 ∧ j = 14))
    (bs xs acc : Bits) {f t : ℕ} {out tail : Bits}
    (h : trace code f ⟨j, xs, [], acc⟩ = some (out, tail, t)) :
    trace code (f + (frame bs).length) ⟨i, frame bs ++ xs, [], acc⟩ =
      some (out, tail, t + (frame bs).length) := by
  induction bs with
  | nil =>
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact congrArg (QueueFront.add 1) h
  | cons b bs ih =>
    rw [frame, List.length_cons, List.length_cons, ← Nat.add_assoc, ← Nat.add_assoc]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases b <;> exact congrArg (QueueFront.add 1) (congrArg (QueueFront.add 1) ih)

private theorem digits (bs xs acc : Bits) {f t : ℕ} {out tail : Bits}
    (h : trace code f ⟨9, xs, [], bs.reverse ++ acc⟩ = some (out, tail, t)) :
    trace code (f + (3 * bs.length + 1)) ⟨5, frame bs ++ xs, [], acc⟩ =
      some (out, tail, t + (3 * bs.length + 1)) := by
  induction bs generalizing acc with
  | nil =>
    rw [List.length_nil, Nat.mul_zero]
    exact congrArg (QueueFront.add 1) h
  | cons b bs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    have he := ih (b :: acc) h
    rw [List.length_cons, show 3 * (bs.length + 1) + 1 = 3 * bs.length + 1 + 3 by omega,
      ← Nat.add_assoc, ← Nat.add_assoc]
    cases b <;> exact congrArg (QueueFront.add 1) (congrArg (QueueFront.add 1)
      (congrArg (QueueFront.add 1) he))

def word (x y a b tail : Bits) :=
  frame (false :: x) ++ (frame y ++ (frame a ++ (frame b ++ tail)))

def ticks (x y a b : Bits) :=
  1 + (frame b).length + (frame a).length + (3 * y.length + 1) + (frame x).length + 3

theorem execution (x y a b tail : Bits) (f : ℕ) :
    trace code (f + ticks x y a b) ⟨0, word x y a b tail, [], []⟩ =
      some (true :: y, tail, ticks x y a b) := by
  have e : trace code (f + 1) ⟨14, tail, [], y.reverse ++ [true]⟩ =
      some (true :: y, tail, 1) := by
    change some ((y.reverse ++ [true]).reverse, tail, (1 : ℕ)) = _
    rw [List.reverse_append, List.reverse_reverse]
    rfl
  have hb := skip (.inr (.inr ⟨rfl, rfl⟩)) b _ _ e
  have ha := skip (.inr (.inl ⟨rfl, rfl⟩)) a _ _ hb
  have hy := digits y _ [true] ha
  have hx := skip (.inl ⟨rfl, rfl⟩) x _ _ hy
  unfold ticks
  rw [← Nat.add_assoc f, ← Nat.add_assoc f, ← Nat.add_assoc f, ← Nat.add_assoc f,
    ← Nat.add_assoc f]
  exact congrArg (QueueFront.add 1) (congrArg (QueueFront.add 1) (congrArg (QueueFront.add 1) hx))

def read (xs : Bits) := trace code (2 * xs.length + 2) ⟨0, xs, [], []⟩

theorem terminal : read (frame [true]) = some ([], [], 4) := by rfl

theorem scan (x y a b tail : Bits) :
    read (word x y a b tail) = some (true :: y, tail, ticks x y a b) ∧
      ticks x y a b ≤ 2 * (word x y a b []).length := by
  have h : ticks x y a b ≤ 2 * (word x y a b []).length ∧
      ticks x y a b ≤ 2 * (word x y a b tail).length + 2 := by
    simp only [word, ticks, List.length_append, List.length_cons, List.length_nil,
      SystemFrames.frame_length]
    omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le h.2
  exact ⟨by rw [read, hf, Nat.add_comm]; exact execution _ _ _ _ _ _, h.1⟩

abbrev View (k : ℕ) := Σ n, LiftPath.Path n k × Option Bits

def view {k : ℕ} (r : Residual k) : View k := ⟨r.s.n, r.path, r.ellipsoid⟩

def finish (k n : ℕ) (rest : Bits) (t : ℕ) : Option (Option (View k) × ℕ) := do
  let (p, zs, u) ← ResidualPath.parse n k rest
  let (e, _, v) ← ResidualFrame.parse zs
  return (some ⟨n, p, e⟩, t + u + v)

def probe (k : ℕ) (xs : Bits) : Option (Option (View k) × ℕ) := do
  let (tag, rest, t) ← read xs
  match tag with
  | [] => return (none, t)
  | false :: _ => none
  | true :: ds => finish k (ds.foldr Nat.bit 0) rest t

theorem empty (k : ℕ) : probe k (frame [true]) = some (none, 4) := by rfl

theorem layout (s : SystemReader.Input) (ys rest : Bits) :
    output ys s rest = word (ys ++ [true] ++ s.m.bits) s.n.bits
      (QueueBlocks.data (entries s)) (QueueBlocks.data (rhs s)) rest := by
  rw [output, QueuePair.header, FramePair.natural_frame, List.append_assoc]
  rfl

theorem locate {k : ℕ} (r : Residual k) (ys : Bits) :
    ∃ t, t ≤ 2 * (output ys r.s (suffixOf r [])).length ∧
      ∀ tail, probe k (output ys r.s (suffixOf r tail)) = some (some (view r), t) := by
  let x := ys ++ [true] ++ r.s.m.bits
  let y := r.s.n.bits
  let a := QueueBlocks.data (entries r.s)
  let b := QueueBlocks.data (rhs r.s)
  have hf (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit c n h ih => rw [Nat.bits_append_bit n c h, List.foldr_cons, ih]
  obtain ⟨u, hu⟩ := QueueTransfer.path_read _ _ r.path
  obtain ⟨v, hv, bv⟩ := ResidualPath.reads _ _ r.path []
  rw [hu] at hv
  have he := (Prod.mk.inj (Prod.mk.inj (Option.some.inj hv)).2).2
  subst v
  refine ⟨ticks x y a b + u + (3 * r.ellipsoid.elim 0 List.length + 4), ?_, ?_⟩
  · have hs := (scan x y a b []).2
    rw [layout]
    change _ ≤ 2 * (word x y a b (suffixOf r [])).length
    simp only [word, suffixOf, List.length_append, List.length_nil, ResidualFrame.length] at hs ⊢
    omega
  · intro tail
    rw [layout, probe, (scan x y a b (suffixOf r tail)).1]
    simp only [Option.bind_eq_bind, Option.bind_some, y, hf]
    simp only [finish, suffixOf, hu, Option.bind_eq_bind, Option.bind_some,
      ResidualFrame.exact, Option.pure_def]
    rfl

theorem live {k : ℕ} (r : Residual k) (ys tail : Bits) :
    let z := output ys r.s (suffixOf r tail)
    ∃ t, probe k z = some (some (view r), t) ∧ t ≤ 2 * z.length := by
  intro z
  obtain ⟨t, ht, hs⟩ := locate r ys
  refine ⟨t, hs tail, ht.trans ?_⟩
  simp only [z, output, QueueBlocks.output, suffixOf, List.length_append, List.length_nil]
  omega

end FlatnessBits.QueueLocate
