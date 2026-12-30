/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Signed

/-! Count a unary stream on two stacks. Each pair of marks contributes
one mark to the next pass. The remainder is emitted as the low bit.
An empty pass ends with a nonnegative sign bit. -/
namespace FlatnessBits.UnaryValue
open Polynomial
open ProgramChain (Steps step stop join)

def code : Program :=
  [.pop false 7 10 1, .pop false 5 10 2, .push true true 3, .pop false 4 10 1,
   .emit false 6, .emit true 6, .pop true 0 10 9, .emit false 8, .halt, .push false true 6]

private def marks (s : ℕ) := List.replicate s true

private theorem reset (k i : ℕ) (acc : Bits) :
    Steps code ⟨6, marks i, marks k, acc⟩ ⟨0, marks (k+i), [], acc⟩ (2*k+1) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.zero_add]
    exact step (i := .pop true 0 10 9) rfl rfl stop
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, Nat.succ_add, ← Nat.add_succ]
    refine step (i := .pop true 0 10 9) rfl rfl ?_
    exact step (i := .push false true 6) rfl rfl (ih (i+1))

private theorem scan (k i : ℕ) (b : Bool) (acc : Bits) (start : Bool)
    (h : k = 0 → b = true ∨ start = false) :
    Steps code ⟨if start then 0 else 3, marks (Nat.bit b k), marks i, acc⟩
      ⟨6, [], marks (k+i), b::acc⟩ (3*k+2+(if b then 1 else 0)) := by
  induction k generalizing i start with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | false =>
      rw [(h rfl).resolve_left (by decide)]
      refine step (i := .pop false 4 10 1) rfl rfl ?_
      exact step (i := .emit false 6) rfl rfl stop
    | true =>
      have hs : Steps code ⟨1, [], marks i, acc⟩ ⟨6, [], marks i, true::acc⟩ 2 :=
        step (i := .pop false 5 10 2) rfl rfl (step (i := .emit true 6) rfl rfl stop)
      cases start
      · exact step (i := .pop false 4 10 1) rfl rfl hs
      · exact step (i := .pop false 7 10 1) rfl rfl hs
  | succ k ih =>
    rw [show Nat.bit b (k+1) = Nat.bit b k + 2 by cases b <;> simp [Nat.bit] <;> omega,
      Nat.succ_add, ← Nat.add_succ,
      show 3*(k+1)+2+(if b then 1 else 0) = 3*k+2+(if b then 1 else 0)+1+1+1 by omega]
    have hs : Steps code ⟨1, marks (Nat.bit b k+1), marks i, acc⟩
        ⟨6, [], marks (k+(i+1)), b::acc⟩ (3*k+2+(if b then 1 else 0)+1+1) :=
      step (i := .pop false 5 10 2) rfl rfl
        (step (i := .push true true 3) rfl rfl (ih (i+1) false (fun _ ↦ Or.inr rfl)))
    cases start
    · exact step (i := .pop false 4 10 1) rfl rfl hs
    · exact step (i := .pop false 7 10 1) rfl rfl hs

private theorem loop (s : ℕ) (acc : Bits) :
    ∃ t, execute code t ⟨0, marks s, [], acc⟩ =
      some (acc.reverse ++ (s.bits ++ [false]), t) ∧ t ≤ 8*s+3 := by
  induction s using Nat.binaryRec' generalizing acc with
  | zero =>
    refine ⟨3, ?_, le_rfl⟩
    change some ((false::acc).reverse, 3) = _
    rw [List.reverse_cons]
    rfl
  | bit b m h ih =>
    obtain ⟨u, hu, hb⟩ := ih (b::acc)
    have hs := scan m 0 b acc true (fun hm ↦ Or.inl (h hm))
    have he := join hs (reset m 0 (b::acc))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hu
    rw [Nat.bits_append_bit m b h, List.cons_append]
    refine ⟨_, he hu, ?_⟩
    cases b <;> simp [Nat.bit] at * <;> omega

theorem decoded (s : ℕ) : Binary.decode (s.bits ++ [false]) = (s : ℤ) := by
  induction s using Nat.binaryRec' with
  | zero => rfl
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h, List.cons_append, Binary.decode, ih]
    cases b <;> simp [Nat.bit]
    omega

def routine : BitRoutine where
  code := code
  fuel := fun s ↦ 8*s+3
  polynomial := ⟨8*X+3, by simp⟩

theorem emits (s : ℕ) :
    routine.Emits (List.replicate s true) (s.bits ++ [false]) := by
  obtain ⟨t, ht, hb⟩ := loop s []
  refine ⟨t, run_mono (p := code) ht ?_⟩
  simpa only [routine, List.length_replicate] using hb

def run (xs : Bits) : Option (ℕ × ℕ) := do
  let (ys, t) ← FlatnessBits.run routine.code xs (routine.fuel xs.length)
  return ((Binary.decode ys).toNat, t)

theorem linear (s : ℕ) :
    ∃ t, run (List.replicate s true) = some (s, t) ∧ t ≤ 8*s+3 := by
  obtain ⟨t, ht, _, hb⟩ := BitRoutine.measured (emits s)
  refine ⟨t, ?_, by simpa only [routine, List.length_replicate] using hb⟩
  simp only [run, ht, Option.bind_eq_bind, Option.bind_some, decoded, Int.toNat_natCast, Option.pure_def]

theorem certified : ∃ p : Polynomial ℕ, ∀ s : ℕ, ∃ t,
    run (List.replicate s true) = some (s, t) ∧ t ≤ p.eval s := by
  refine ⟨8*X+3, fun s ↦ ?_⟩
  simpa only [eval_add, eval_mul, eval_X, eval_ofNat] using linear s

end FlatnessBits.UnaryValue
