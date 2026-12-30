/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RowHeader

/-! Progress of the reduced rational parser on arbitrary words.
The digit machine contains no push instruction. Reading the integer
sign consumes at least one bit before either field is decoded. -/
namespace FlatnessBits.RowProgress
open ReadDigits

private theorem step {s u : Config} {i : Instr} (hi : code[s.pc]? = some i)
    (ha : advance s i = some u) : u.left.length ≤ s.left.length := by
  have hm := List.mem_of_getElem? hi
  simp only [code, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [advance, Bool.false_eq_true, if_false, Option.some.injEq] at ha <;>
    first | cases ha; simp | contradiction

theorem shorter {s : Config} {f t : ℕ} {out tail : Bits}
    (h : trace code f s = some (out, tail, t)) : tail.length ≤ s.left.length := by
  induction f generalizing s t with
  | zero => cases h
  | succ f ih =>
    cases hi : code[s.pc]? with
    | none => simp [trace, hi] at h
    | some i =>
      rw [trace, hi] at h
      cases ha : advance s i with
      | none =>
        simp only [Option.bind_eq_bind, Option.bind_some, ha, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2.1]
      | some u =>
        simp only [Option.bind_eq_bind, Option.bind_some, ha] at h
        obtain ⟨⟨x, y, v⟩, hv, he⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he) |>.imp_right Prod.mk.inj
        exact (ih hv).trans (step hi ha)

theorem sign {xs ys : Bits} {v : ℤ} {t : ℕ} (h : int xs = some (v, ys, t)) :
    ys.length < xs.length := by
  unfold int at h
  obtain ⟨⟨bs, tail, c⟩, hc, he⟩ := Option.bind_eq_some_iff.mp h
  cases bs with
  | nil => contradiction
  | cons b bs =>
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he) |>.imp_right Prod.mk.inj
    cases xs with
    | nil => cases hc
    | cons x xs =>
      rw [List.length_cons, Nat.mul_succ] at hc
      have go {f : ℕ} {s : Config} (hs : s.left = xs)
          (hh : QueueFront.add 1 (trace code f s) = some (b :: bs, tail, c)) :
          tail.length < (x :: xs).length := by
        obtain ⟨⟨d, z, l⟩, hl, he⟩ := Option.bind_eq_some_iff.mp hh
        have ht := (Prod.mk.inj (Prod.mk.inj (Option.some.inj he)).2).1
        have hb := shorter hl
        rw [hs, ht] at hb
        exact Nat.lt_succ_of_le hb
      cases x
      · exact go (f := 2 * xs.length + 1) (s := ⟨1, xs, [], []⟩) rfl hc
      · exact go (f := 2 * xs.length + 1) (s := ⟨2, xs, [], []⟩) rfl hc

theorem fraction {xs ys : Bits} {q : ℚ} {t : ℕ}
    (h : ReducedInput.fraction xs = some (q, ys, t)) : ys.length < xs.length := by
  unfold ReducedInput.fraction at h
  obtain ⟨⟨a, z, i⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨d, y, j⟩, hd, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.bind_eq_bind] at h
  split at h
  · contradiction
  simp only [Option.pure_def, Option.bind_some] at h
  obtain ⟨⟨r, v⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he) |>.imp_right Prod.mk.inj
  unfold nat at hd
  obtain ⟨⟨bs, tail, l⟩, hl, he⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he) |>.imp_right Prod.mk.inj
  exact lt_of_le_of_lt (shorter hl) (sign ha)

end FlatnessBits.RowProgress
