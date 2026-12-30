/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PolyReader

/-! Read the tag and all signed entries of a canonical flatness answer.
Counts include the header machine and each integer-machine invocation.
The host folds the digit lists, supplies fuel, and assembles the answer. -/
namespace FlatnessBits.CertificateReader
open Polynomial

def header (xs : Bits) : Option (Bits × Bits × ℕ) :=
  ReadDigits.trace [.pop false 4 1 2, .emit false 3, .emit true 3, .halt]
    3 ⟨0, xs, [], []⟩

theorem header_spec (b : Bool) (xs : Bits) : header (b :: xs) = some ([b], xs, 3) := by
  cases b <;> rfl

def read (n : ℕ) (xs : Bits) : Option (Sum (Fin n → ℤ) (Fin n → ℤ) × ℕ) := do
  let ([b], ys, t) ← header xs | none
  let (z, [], u) ← ReadSystem.many ReadDigits.int n ys | none
  return ((if b then Sum.inr z else Sum.inl z), t + u)

theorem body {n : ℕ} (z : Fin n → ℤ) :
    ∃ t, ReadSystem.many ReadDigits.int n (vector z) = some (z, [], t) ∧
      t ≤ (vector z).length * 2 := by
  have h : PolyReader.Reads ReadDigits.int integer 2 := by
    intro x tail
    refine ⟨_, ReadDigits.int_spec x tail, ?_⟩
    rw [eval_ofNat, integer, List.length_cons, natural_length]
    omega
  have hv := PolyReader.many_spec h n z []
  simpa only [List.append_nil, vector, eval_ofNat] using hv

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (a : Sum (Fin n → ℤ) (Fin n → ℤ)),
    ∃ t, read n (encodeAnswer a) = some (a, t) ∧ t ≤ p.eval (encodeAnswer a).length := by
  refine ⟨X * 2 + 1, ?_⟩
  intro n a
  cases a with
  | inl z =>
    obtain ⟨t, ht, hb⟩ := body z
    refine ⟨3 + t, ?_, ?_⟩
    · rw [encodeAnswer, read, header_spec]
      simp [ht]
    · rw [encodeAnswer, List.length_cons, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
      omega
  | inr z =>
    obtain ⟨t, ht, hb⟩ := body z
    refine ⟨3 + t, ?_, ?_⟩
    · rw [encodeAnswer, read, header_spec]
      simp [ht]
    · rw [encodeAnswer, List.length_cons, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
      omega

end FlatnessBits.CertificateReader
