/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowProgress

/-! Synchronized rational streams. Each successful right-hand side read
drives one matrix row. Both streams must end together, including at width
zero, where every individual row consumes zero coefficient bits. -/
namespace FlatnessBits.RowStream
open ReadSystem QueuePrefix

def loop (n : ℕ) : ℕ → Bits → Bits → Option (Rows n × ℕ)
  | 0, _, _ => none
  | f + 1, a, b => do
    let (stop, bs, c) ← QueueGuard.peek b
    if stop then
      let (true, _, d) ← QueueGuard.peek a | none
      return (⟨0, Matrix.of Fin.elim0, Fin.elim0⟩, c + d)
    else
      let (q, ys, w) ← ReducedInput.fraction bs
      let (v, xs, u) ← many ReducedInput.fraction n a
      let (⟨m, A, rhs⟩, t) ← loop n f xs ys
      return (⟨m + 1, Matrix.of (Fin.cons v (fun i ↦ A i)), Fin.cons q rhs⟩, c + w + u + t)

private theorem rest {b bs : Bits} {c : ℕ} (h : QueueGuard.peek b = some (false, bs, c)) : bs = b := by
  cases b with
  | nil => rw [QueueGuard.empty] at h; cases h
  | cons x xs =>
    rw [QueueGuard.occupied (List.cons_ne_nil x xs)] at h
    exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).1.symm

def read (n : ℕ) (a b : Bits) : Option (Rows n × ℕ) :=
  match _h : QueueGuard.peek b with
  | none => none
  | some (true, _, c) => do
    let (true, _, d) ← QueueGuard.peek a | none
    return (⟨0, Matrix.of Fin.elim0, Fin.elim0⟩, c + d)
  | some (false, bs, c) =>
    match _hh : ReducedInput.fraction bs with
    | none => none
    | some (q, ys, w) => do
      let (v, xs, u) ← many ReducedInput.fraction n a
      let (⟨m, A, rhs⟩, t) ← read n xs ys
      return (⟨m + 1, Matrix.of (Fin.cons v (fun i ↦ A i)), Fin.cons q rhs⟩, c + w + u + t)
termination_by b.length
decreasing_by
  rw [← rest _h]
  exact RowProgress.fraction _hh

theorem reference (n : ℕ) (a b : Bits) (f : ℕ) (hf : b.length < f) :
    read n a b = loop n f a b := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    cases b with
    | nil => rw [read, loop, QueueGuard.empty]; rfl
    | cons x xs =>
      rw [read, loop, QueueGuard.occupied (List.cons_ne_nil x xs)]
      simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, if_false]
      cases hh : ReducedInput.fraction (x :: xs) with
      | none => rfl
      | some z =>
        obtain ⟨q, ys, w⟩ := z
        have hlen := RowProgress.fraction hh
        cases hv : many ReducedInput.fraction n a with
        | none => rfl
        | some z =>
          obtain ⟨v, a', u⟩ := z
          simp only [Option.bind_some, ih a' ys (by omega)]

theorem read_eq (n : ℕ) (a b : Bits) :
    read n a b = loop n (b.length + 1) a b := reference n a b _ (Nat.lt_succ_self _)

theorem synchronized {n m : ℕ} {a b : Bits} {A : Fin m → Fin n → ℚ}
    {rhs : Fin m → ℚ} {f u w : ℕ}
    (ha : many (many ReducedInput.fraction n) m a = some (A, [], u))
    (hb : many ReducedInput.fraction m b = some (rhs, [], w)) (hf : m < f) :
    loop n f a b = some (⟨m, Matrix.of A, rhs⟩, u + w + (4 * m + 6)) := by
  induction m generalizing f a b u w with
  | zero =>
    cases f with
    | zero => omega
    | succ f =>
      simp only [many, Option.some.injEq, Prod.mk.injEq] at ha hb
      obtain ⟨rfl, rfl, rfl⟩ := ha
      obtain ⟨rfl, rfl, rfl⟩ := hb
      rfl
  | succ m ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [many] at ha hb
      obtain ⟨⟨x, xs, i⟩, hx, h⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨⟨X, as', j⟩, hX, eq⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp_right Prod.mk.inj
      obtain ⟨⟨y, ys, l⟩, hy, h⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨⟨Y, bs', k⟩, hY, eq⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp_right Prod.mk.inj
      have ne : b ≠ [] := by
        intro h
        subst b
        change none = some (y, ys, l) at hy
        cases hy
      have ht := ih hX hY (Nat.lt_of_succ_lt_succ hf)
      rw [loop, QueueGuard.occupied ne]
      simp only [Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, if_false, hy, hx, ht,
        Option.pure_def]
      congr 2
      omega

theorem measured (s : SystemReader.Input) :
    let a := QueueBlocks.data (QueueLayout.entries s)
    let b := QueueBlocks.data (QueueLayout.rhs s)
    ∃ u w, many (many ReducedInput.fraction s.n) s.m a = some ((fun i ↦ s.A i), [], u) ∧
      many ReducedInput.fraction s.m b = some (s.b, [], w) ∧
      read s.n a b = some (matrix s, u + w + (4 * s.m + 6)) := by
  intro a b
  obtain ⟨u, hu, _⟩ := QueueUnpack.rows s
  obtain ⟨w, hw, _⟩ := QueueUnpack.vectors s.m s.b []
  rw [List.append_nil] at hw
  change many ReducedInput.fraction s.m b = _ at hw
  have hs : s.m ≤ b.length := (QueueLayout.shape s).2.symm.le.trans (QueueLayout.enough _)
  refine ⟨u, w, hu, hw, ?_⟩
  rw [read_eq]
  exact synchronized hu hw (Nat.lt_succ_of_le hs)

end FlatnessBits.RowStream
