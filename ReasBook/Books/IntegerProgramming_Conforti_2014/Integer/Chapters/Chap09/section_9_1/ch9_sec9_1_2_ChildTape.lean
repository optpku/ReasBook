/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitSystem

/-! Decode the word at a fixed-row recursion edge. The producer proves
canonical encoding. The consumer requires both dimensions to agree and
requires end-of-input after the right hand side. No parent matrix or
parent right hand side is available to this interface. -/
namespace FlatnessBits.ChildTape
open Polynomial

abbrev Data (m n : ℕ) := Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)

def check (m n : ℕ) (s : SystemReader.Input) : Option (Data m n) :=
  if h : s.m = m ∧ s.n = n then
    some (cast (show Data s.m s.n = Data m n by rw [h.1, h.2]) (s.A, s.b))
  else none

def read (m n : ℕ) (xs : Bits) : Option (Data m n × ℕ) := do
  let (s, [], t) ← PolyReader.parse ReducedInput.fraction xs | none
  let z ← check m n s
  return (z, t)

noncomputable def budget : Polynomial ℕ := 2 * X + X * ReducedInput.limit

theorem parse (s : SystemReader.Input) (tail : Bits) : ∃ t,
    PolyReader.parse ReducedInput.fraction (s.encode ++ tail) = some (s, tail, t) ∧
    t ≤ budget.eval s.encode.length :=
  PolyReader.parse_spec _ _ ReducedInput.polynomial s tail

theorem trailing (s : SystemReader.Input) (b : Bool) (tail : Bits) (m n : ℕ) :
    read m n (s.encode ++ b :: tail) = none := by
  obtain ⟨_, ht, _⟩ := parse s (b :: tail)
  simp [read, ht]

theorem wrong_shape (s : SystemReader.Input) (m n : ℕ) (h : s.m ≠ m ∨ s.n ≠ n) :
    read m n s.encode = none := by
  obtain ⟨_, ht, _⟩ := parse s []
  rw [List.append_nil] at ht
  have hn : ¬ (s.m = m ∧ s.n = n) := fun e ↦ h.elim (· e.1) (· e.2)
  simp [read, ht, check, hn]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem measured :
    ∃ d, read m n (system A b) = some ((A, b), d) ∧ d ≤ budget.eval (system A b).length := by
  obtain ⟨d, hd, hb⟩ := parse ⟨m, n, A, b⟩ []
  rw [List.append_nil] at hd
  change PolyReader.parse ReducedInput.fraction (system A b) = _ at hd
  exact ⟨d, by simp [read, hd, check], hb⟩

def call {α : Type} (child : Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Bits → Option (α × ℕ))
    (xs : Bits) : Option (α × ℕ) := do
  let ((M, r), d) ← read m n xs
  let (a, u) ← child M r xs
  return (a, d + u)

theorem handoff {α : Type}
    (child : Matrix (Fin m) (Fin n) ℚ → (Fin m → ℚ) → Bits → Option (α × ℕ))
    {a : α} {v : ℕ} (hv : child A b (system A b) = some (a, v)) :
    ∃ d, call child (system A b) = some (a, d + v) ∧ d ≤ budget.eval (system A b).length := by
  obtain ⟨d, hd, hb⟩ := measured A b
  exact ⟨d, by simp [call, hd, hv], hb⟩

theorem emitted {u : ℕ}
    (h : EmitSystem.run ⟨m, n, A, b⟩ = some (system A b, u)) :
    (system A b).length < u := by
  have h' := cost_bounds h
  simpa using h'.2.2

end FlatnessBits.ChildTape
