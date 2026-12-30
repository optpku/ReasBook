/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowCompletion
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StreamPrefix

/-! Execute the digit reader by consuming the next instruction block.
No length of the unconsumed suffix is calculated. The specification
retains the exact instruction count and rejection of truncated frames. -/
namespace FlatnessBits.RowDigits
open ReadDigits ReadSystem QueuePrefix

def scan : Bits → Bits → ℕ → Option (Bits × Bits × ℕ)
  | [], _, _ => none
  | false :: xs, acc, c => some (acc.reverse, xs, 2 + c)
  | [true], _, _ => none
  | true :: b :: xs, acc, c => scan xs (b :: acc) (c + 3)

def plus (c : ℕ) (r : Option (Bits × Bits × ℕ)) := do
  let (ds, ys, t) ← r
  return (ds, ys, t + c)

private theorem more (c : ℕ) (r : Option (Bits × Bits × ℕ)) :
    plus c (plus 1 (plus 1 (plus 1 r))) = plus (c + 3) r := by
  rcases r with _ | ⟨ds, ys, t⟩
  · rfl
  · simp [plus]
    omega

theorem execution (xs acc : Bits) (c f : ℕ) (hf : 2 * xs.length ≤ f) :
    scan xs acc c = plus c (trace code f ⟨3,xs,[],acc⟩) := by
  match xs with
  | [] =>
    match f with
    | 0 | 1 | _+2 => rfl
  | false :: xs =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f-2, by simp only [List.length_cons] at hf; omega⟩
    rfl
  | [true] =>
    match f with
    | 0 | 1 | 2 | _+3 => rfl
  | true :: b :: xs =>
    simp only [List.length_cons] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 3 := ⟨f-3, by omega⟩
    rw [scan, execution xs _ _ g (by omega), ← more]
    cases b <;> rfl

def unsigned (xs : Bits) : Option (ℕ × Bits × ℕ) := do
  let (ds,ys,t) ← scan xs [] 0
  return (ds.foldr Nat.bit 0,ys,t)

def signed : Bits → Option (ℤ × Bits × ℕ)
  | [] => none
  | b :: xs => do
    let (s :: ds,ys,t) ← scan xs [b] 2 | none
    let k := (ds.foldr Nat.bit 0 : ℕ)
    return ((if s then -(k : ℤ) else k),ys,t)

theorem unsigned_eq : unsigned = ReadDigits.nat := by
  funext xs
  unfold unsigned ReadDigits.nat
  rw [execution xs [] 0 (2 * xs.length) le_rfl]
  rcases trace code (2 * xs.length) ⟨3,xs,[],[]⟩ with _ | ⟨ds,ys,t⟩ <;> rfl

theorem signed_eq : signed = ReadDigits.int := by
  funext xs
  cases xs with
  | nil => rfl
  | cons b xs =>
    rw [signed, ReadDigits.int, List.length_cons, Nat.mul_succ, execution xs [b] 2 (2 * xs.length) le_rfl]
    have he : trace code (2 * xs.length + 2) ⟨0,b :: xs,[],[]⟩ =
        plus 1 (plus 1 (trace code (2 * xs.length) ⟨3,xs,[],[b]⟩)) := by
      cases b <;> rfl
    rw [he]
    rcases trace code (2 * xs.length) ⟨3,xs,[],[b]⟩ with _ | ⟨ds,ys,t⟩ <;> rfl

def fraction : ReadSystem.Parser ℚ := fun xs ↦ do
  let (a,ys,t) ← signed xs
  let (d,zs,u) ← unsigned ys
  if d = 0 then return ← none
  let (q,v) ← ReducedInput.ratio a d
  return (q,zs,t+u+v)

theorem fraction_eq : fraction = ReducedInput.fraction := by
  unfold fraction ReducedInput.fraction
  rw [signed_eq, unsigned_eq]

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
    match _hh : fraction bs with
    | none => none
    | some (q, ys, w) => do
      let (v, xs, u) ← many fraction n a
      let (⟨m, A, rhs⟩, t) ← read n xs ys
      return (⟨m + 1, Matrix.of (Fin.cons v (fun i ↦ A i)), Fin.cons q rhs⟩, c + w + u + t)
termination_by b.length
decreasing_by
  rw [← rest _h]
  rw [fraction_eq] at _hh
  exact RowProgress.fraction _hh

theorem reference (n : ℕ) (a b : Bits) (f : ℕ) (hf : b.length < f) :
    read n a b = RowStream.loop n f a b := by
  induction f generalizing a b with
  | zero => omega
  | succ f ih =>
    cases b with
    | nil => rw [read, RowStream.loop, fraction_eq, QueueGuard.empty]; rfl
    | cons x xs =>
      rw [read, RowStream.loop, fraction_eq, QueueGuard.occupied (List.cons_ne_nil x xs)]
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

theorem read_eq : read = RowStream.read := by
  funext n a b
  rw [RowStream.read_eq, reference n a b _ (Nat.lt_succ_self _)]

def payload : Parser Bits := fun xs ↦ scan xs [] 0

theorem payload_eq : payload = QueueUnpack.payload := by
  funext xs
  unfold payload QueueUnpack.payload
  rw [execution xs [] 0 (2 * xs.length) le_rfl]
  rcases trace code (2 * xs.length) ⟨3,xs,[],[]⟩ with _ | ⟨ds,ys,t⟩ <;> rfl

def unpack (n : ℕ) (ticks xs : Bits) : Option (Bits × QueuePrefix.Rows n × ℕ) := do
  let (ys, z, t) ← RowHeader.read ticks.length xs
  let (a, y, i) ← payload z
  let (b, _, j) ← payload y
  let (s, v) ← read n a b
  return (ys, s, t + i + j + v)

theorem unpack_eq : unpack = StreamPrefix.read := by
  unfold unpack StreamPrefix.read
  rw [read_eq, payload_eq]

theorem room {m : ℕ} {b tail : Bits} {rhs : Fin m → ℚ} {t : ℕ}
    (h : many fraction m b = some (rhs, tail, t)) : m + tail.length ≤ b.length := by
  induction m generalizing b t with
  | zero =>
    simp only [many, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2.1, Nat.zero_add]
  | succ m ih =>
    rw [many] at h
    obtain ⟨⟨q, ys, l⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨Y, bs', k⟩, hY, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq) |>.imp_right Prod.mk.inj
    rw [fraction_eq] at hq
    have hlt := RowProgress.fraction hq
    have hle := ih hY
    omega

theorem complete {n m : ℕ} {a b : Bits} {A : Matrix (Fin m) (Fin n) ℚ}
    {rhs : Fin m → ℚ} {t : ℕ} :
    read n a b = some (⟨m, A, rhs⟩, t) ↔
      ∃ u w, many (many fraction n) m a = some ((fun i ↦ A i), [], u) ∧
      many fraction m b = some (rhs, [], w) ∧ t = u + w + (4 * m + 6) := by
  rw [read_eq, RowCompletion.complete, ← fraction_eq]
  exact ⟨And.right, fun h ↦ ⟨by
    obtain ⟨_, _, _, hb, _⟩ := h
    simpa using room hb, h⟩⟩

end FlatnessBits.RowDigits
