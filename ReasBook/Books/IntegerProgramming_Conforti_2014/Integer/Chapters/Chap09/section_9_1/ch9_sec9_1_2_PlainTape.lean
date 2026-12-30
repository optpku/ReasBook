/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LowHeader

/-! A trace is proof data. Each call starts with the preceding right stack
and ends at the actual halt of the ten-instruction writer. -/
namespace FlatnessBits.PlainTape
open LowBuffer Binary
open QueueFields (Output)

inductive Trace : Output → Output → Prop
  | empty (a) : Trace a a
  | step (tag : Bool) (xs : Bits) (a b : Output) (d : ℕ)
      (clock : b.2 = a.2+d)
      (last : walk (d-1) ⟨if tag then 4 else 0,xs,a.1,[]⟩ = some ⟨3,[],b.1,[]⟩)
      (halt : execute code d ⟨if tag then 4 else 0,xs,a.1,[]⟩ = some ([],d)) :
      Trace a b
  | chain {a b c} : Trace a b → Trace b c → Trace a c

structure Written (f : Writer) (xs : Bits) : Prop where
  cost : Writes f xs
  trace : ∀ a, Trace a (f a)

theorem skip : Written id [] := ⟨LowBuffer.identity, .empty⟩

theorem join {f g : Writer} {xs ys : Bits} (hf : Written f xs) (hg : Written g ys) :
    Written (g ∘ f) (xs ++ ys) :=
  ⟨LowBuffer.seq hf.cost hg.cost, fun a ↦ .chain (hf.trace a) (hg.trace _)⟩

theorem bit (b : Bool) : Written (put [b]) [b] := by
  refine ⟨literal _ (by simp), fun a ↦ ?_⟩
  have h := ran false [b] a.1
  exact .step false [b] a _ 4 (by simp [put, StackAppend.push_eq]) h.1 h.2

theorem chunk (xs : Bits) : Written (enclose xs) (frame xs) := by
  refine ⟨block _, fun a ↦ ?_⟩
  refine .step true xs a _ (3*xs.length+3) (by simp [enclose, framed]) ?_ ?_
  · simp only [enclose, framed]
    exact frame_steps xs a.1
  · exact done (frame_steps xs a.1)

def unsigned (n : ℕ) := enclose n.bits
def signed (z : ℤ) := unsigned z.natAbs ∘ put [decide (z < 0)]
def fraction (q : ℚ) := unsigned q.den ∘ signed q.num

theorem nat_ok (n : ℕ) : Written (unsigned n) (natural n) := by
  rw [FramePair.natural_frame]
  exact chunk _

theorem int_ok (z : ℤ) : Written (signed z) (integer z) := join (bit _) (nat_ok _)
theorem rat_ok (q : ℚ) : Written (fraction q) (rational q) := join (int_ok _) (nat_ok _)

theorem visit {α : Type} {f : α → Writer} {g : α → Bits} (h : ∀ x, Written (f x) (g x))
    {n : ℕ} (v : Fin n → α) : Written (each f v) ((List.ofFn v).flatMap g) := by
  induction n with
  | zero => simpa [each] using skip
  | succ n ih =>
    rw [each, List.ofFn_succ, List.flatMap_cons]
    exact join (h _) (ih _)

theorem grid {α : Type} {f : α → Writer} {g : α → Bits} (h : ∀ x, Written (f x) (g x))
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) α) (b : Fin m → α) :
    Written (LowTable.table f A b)
      (((List.ofFn (fun i ↦ A i)).flatMap List.ofFn ++ List.ofFn b).flatMap g) := by
  rw [List.flatMap_append, List.flatMap_assoc]
  exact join (visit (fun v ↦ visit h v) _) (visit h _)

def header (s : SystemReader.Input) :=
  LowTable.table fraction s.A s.b ∘ (unsigned s.n ∘ unsigned s.m)

theorem header_ok (s : SystemReader.Input) : Written (header s) s.encode := by
  rw [SystemFrames.encode]
  exact join (join (nat_ok _) (nat_ok _)) (grid rat_ok s.A s.b)

end FlatnessBits.PlainTape
