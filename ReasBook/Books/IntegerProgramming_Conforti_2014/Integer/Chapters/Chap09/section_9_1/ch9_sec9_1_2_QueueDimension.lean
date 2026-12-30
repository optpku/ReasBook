/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueLocate

/-! Fixed control for the dimension field. The exit instruction identifies
the residual dimension. No numerical fold is required to select that exit.
The size of the transition table depends only on the original dimension. -/
namespace FlatnessBits.QueueDimension
open LiftPath

def control (p : Program) : ℕ → Config → Option (ℕ × Bits × ℕ)
  | 0, _ => none
  | f+1, s => do
    let i ← p[s.pc]?
    match advance s i with
    | none => return (s.pc, s.written.reverse, 1)
    | some t =>
      let (pc, out, c) ← control p f t
      return (pc, out, c+1)

theorem projection (p : Program) (f : ℕ) (s : Config) :
    (control p f s).map Prod.snd = execute p f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [control, execute, hi]
    | some i =>
      cases ha : advance s i with
      | none => simp [control, execute, hi, ha]
      | some t =>
        cases ht : control p f t <;> simp [control, execute, hi, ha, ← ih t, ht]

def code (k : ℕ) : Program :=
  [.pop false 3 1 2, .push true false 0, .push true true 0] ++
  (List.ofFn (fun i : Fin (k+1) ↦ Instr.pop true (4+k+i.val) (3+2*i.val) (3+2*i.val+1)) ++
   List.replicate (k+1) Instr.halt)

theorem length (k : ℕ) : (code k).length = 2*k+5 := by
  simp [code]
  omega

theorem table {i k : ℕ} (hi : i ≤ k) :
    (code k)[3+i]? = some (.pop true (4+k+i) (3+2*i) (3+2*i+1)) := by
  simp only [code, List.getElem?_append_right (by simp : [Instr.pop false 3 1 2,
    .push true false 0, .push true true 0].length ≤ 3+i)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using Nat.lt_succ_of_le hi)]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]

theorem exit_at {i k : ℕ} (hi : i ≤ k) : (code k)[4+k+i]? = some .halt := by
  unfold code
  rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil, List.length_ofFn]
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate]

private theorem prepend {p : Program} {s u : Config} {i : Instr} {f j c : ℕ} {out : Bits}
    (hi : p[s.pc]? = some i) (ha : advance s i = some u)
    (h : control p f u = some (j, out, c)) :
    control p (f+1) s = some (j, out, c+1) := by
  rw [control, hi]
  simp only [Option.bind_eq_bind, Option.bind_some, ha, h, Option.pure_def]

private theorem reverse (k : ℕ) (xs ys : Bits) {f j c : ℕ}
    (h : control (code k) f ⟨3, [], xs.reverse ++ ys, []⟩ = some (j, [], c)) :
    control (code k) (f + (2*xs.length+1)) ⟨0, xs, ys, []⟩ =
      some (j, [], c + (2*xs.length+1)) := by
  induction xs generalizing ys with
  | nil => exact prepend rfl rfl h
  | cons b xs ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at h
    rw [List.length_cons, show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega,
      ← Nat.add_assoc, ← Nat.add_assoc]
    cases b <;> exact prepend rfl rfl (prepend rfl rfl (ih _ h))

private theorem digits {k n : ℕ} (hn : n ≤ k) (tail : Bits) {f j c : ℕ}
    (h : control (code k) f ⟨3 + n, [], tail, []⟩ = some (j, [], c)) :
    control (code k) (f + n.bits.length) ⟨3, [], n.bits.reverse ++ tail, []⟩ =
      some (j, [], c + n.bits.length) := by
  induction n using Nat.binaryRec' generalizing f c tail with
  | zero => exact h
  | bit b n hb ih =>
    have he : Nat.bit b n = 2*n + if b then 1 else 0 := by cases b <;> simp [Nat.bit]
    have hl : n ≤ k := by omega
    rw [Nat.bits_append_bit n b hb, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, ← Nat.add_assoc, ← Nat.add_assoc,
      Nat.add_right_comm f, Nat.add_right_comm c]
    apply ih hl
    cases b
    · rw [he, if_neg (by decide), Nat.add_zero] at h
      exact prepend (table hl) rfl h
    · rw [he, if_pos rfl, ← Nat.add_assoc] at h
      exact prepend (table hl) rfl h

theorem select {k n : ℕ} (hn : n ≤ k) (f : ℕ) :
    control (code k) (f + (3*n.bits.length+3)) ⟨0, n.bits, [], []⟩ =
      some (4+k+n, [], 3*n.bits.length+3) := by
  have e : control (code k) (f+1) ⟨4+k+n, [], [], []⟩ = some (4+k+n, [], 1) := by
    rw [control, show (code k)[(⟨4+k+n, [], [], []⟩ : Config).pc]? = _ from exit_at hn]
    rfl
  have a : control (code k) (f+1+1) ⟨3 + n, [], [], []⟩ = some (4+k+n, [], 1+1) :=
    prepend (table hn) rfl e
  have h := reverse k n.bits [] (digits hn [] a)
  rw [show f+1+1+n.bits.length+(2*n.bits.length+1) = f+(3*n.bits.length+3) by omega,
    show 1+1+n.bits.length+(2*n.bits.length+1) = 3*n.bits.length+3 by omega] at h
  exact h

theorem execution {k n : ℕ} (hn : n ≤ k) (f : ℕ) :
    run (code k) n.bits (f + (3*n.bits.length+3)) = some ([], 3*n.bits.length+3) := by
  unfold run
  rw [← projection, select hn]
  rfl

theorem bounded {k n : ℕ} (p : LiftPath.Path n k) : n ≤ k := by
  induction p with
  | stop => exact le_rfl
  | step _ _ _ ih => exact Nat.le_succ_of_le ih

def decode (k : ℕ) (xs : Bits) : Option (ℕ × ℕ) := do
  let (pc, _, c) ← control (code k) (3*xs.length+3) ⟨0, xs, [], []⟩
  return (pc - (4+k), c)

theorem reads {k n : ℕ} (hn : n ≤ k) :
    decode k n.bits = some (n, 3*n.bits.length+3) := by
  have h := select hn 0
  rw [Nat.zero_add] at h
  simp only [decode, h, Option.bind_eq_bind, Option.bind_some, Nat.add_sub_cancel_left,
    Option.pure_def]

open QueueLayout QueueLocate

def probe (k : ℕ) (xs : Bits) : Option (Option (View k) × ℕ) := do
  let (tag, rest, t) ← QueueLocate.read xs
  match tag with
  | [] => return (none, t)
  | false :: _ => none
  | true :: ds =>
    let (n, d) ← decode k ds
    let (p, v) ← finish k n rest t
    return (p, v + d)

theorem terminal (k : ℕ) : probe k (Binary.frame [true]) = some (none, 4) := by rfl

theorem live {k : ℕ} (r : Residual k) (ys tail : Bits) :
    let z := output ys r.s (suffixOf r tail)
    ∃ q, QueueLocate.probe k z = some (some (view r), q) ∧
      probe k z = some (some (view r), q + (3*r.s.n.bits.length+3)) := by
  intro z
  obtain ⟨q, hq, _⟩ := QueueLocate.live r ys tail
  refine ⟨q, hq, ?_⟩
  have hf (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit c n h ih => rw [Nat.bits_append_bit n c h, List.foldr_cons, ih]
  unfold z
  rw [layout, probe, (scan _ _ _ _ _).1]
  rw [layout, QueueLocate.probe, (scan _ _ _ _ _).1] at hq
  simp only [Option.bind_eq_bind, Option.bind_some, hf] at hq
  simp only [Option.bind_eq_bind, Option.bind_some, reads (bounded r.path), hq, Option.pure_def]

end FlatnessBits.QueueDimension
