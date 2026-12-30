/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Unary position of the first marked row. An all-false mask produces
the full length. The machine halts as soon as it encounters a true bit. -/
namespace FlatnessBits.FirstFlag
open Polynomial
open ProgramChain (Steps step stop)

def code : Program := [.pop false 2 1 2, .emit true 0, .halt]

def routine : BitRoutine := ⟨code,fun n ↦ 2*n+2,⟨2*X+2,fun n ↦ by simp⟩⟩

def offset : Bits → ℕ
  | [] => 0
  | true :: _ => 0
  | false :: xs => offset xs + 1

theorem offset_le (xs : Bits) : offset xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih => cases b <;> simp [offset,ih]

private theorem scan (xs acc : Bits) :
    execute code (2 * offset xs + 2) ⟨0,xs,[],acc⟩ =
      some (acc.reverse ++ List.replicate (offset xs) true, 2 * offset xs + 2) := by
  induction xs generalizing acc with
  | nil => rw [offset, List.replicate_zero, List.append_nil]; rfl
  | cons b xs ih =>
    cases b with
    | true => rw [offset, List.replicate_zero, List.append_nil]; rfl
    | false =>
      have ht : Steps code ⟨0,false::xs,[],acc⟩ ⟨0,xs,[],true::acc⟩ 2 :=
        step (i := .pop false 2 1 2) rfl rfl (step (i := .emit true 0) rfl rfl stop)
      rw [offset, show 2 * (offset xs + 1) + 2 = 2 * offset xs + 2 + 2 by omega]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.replicate_succ]
        using ht (ih (true::acc))

theorem execution (xs : Bits) :
    run code xs (2 * offset xs + 2) =
      some (List.replicate (offset xs) true, 2 * offset xs + 2) := scan xs []

theorem measured (xs : Bits) :
    run routine.code xs (routine.fuel xs.length) =
      some (List.replicate (offset xs) true, 2 * offset xs + 2) := by
  apply run_mono (execution xs)
  change 2 * offset xs + 2 ≤ 2 * xs.length + 2
  have := offset_le xs
  omega

theorem offset_spec {m : ℕ} (f : Fin m → Bool) :
    offset (List.ofFn f) = (((List.finRange m).find? f).map Fin.val |>.getD m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.finRange_succ, List.find?_cons, List.find?_map]
    cases hf : f 0 with
    | true => rfl
    | false =>
      rw [offset, ih]
      simp only [Function.comp_def]
      cases (List.finRange m).find? (fun i ↦ f i.succ) <;> rfl

theorem emits {m : ℕ} (f : Fin m → Bool) :
    routine.Emits (List.ofFn f)
      (List.replicate (((List.finRange m).find? f).map Fin.val |>.getD m) true) := by
  rw [← offset_spec]
  exact ⟨_, measured _⟩

def decode (m : ℕ) (bs : Bits) : Option (Fin m) :=
  if h : bs.length < m then some ⟨bs.length,h⟩ else none

theorem decode_spec {m : ℕ} (f : Fin m → Bool) :
    decode m (List.replicate (((List.finRange m).find? f).map Fin.val |>.getD m) true) =
      (List.finRange m).find? f := by
  cases h : (List.finRange m).find? f with
  | none => simp [decode]
  | some i => simp [decode,i.isLt]

end FlatnessBits.FirstFlag
