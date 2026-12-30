/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainDriver

namespace FlatnessBits.PlainSearch
open SystemReader Polynomial

open PlainDriver (amp)

def solve := @TransferLoop.solve PlainDriver.compiled
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ 5*amp k q+2 ∧ w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  exact @TransferLoop.certified PlainDriver.compiled k

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Only the instruction subtotal is allowed to change. -/
theorem same_output :
    let h : MarkerHeader.Encoded n (system A b) := ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩
    (solve n (system A b) h).map Prod.fst = (LowSearch.solve n (system A b) h).map Prod.fst := by
  obtain ⟨_, hf⟩ := certified n
  obtain ⟨_, hg⟩ := LowSearch.certified n
  obtain ⟨x, t, u, hx, hu, _⟩ := hf A b
  obtain ⟨y, s, v, hy, hv, _⟩ := hg A b
  have he := (Prod.mk.inj (Option.some.inj (hu.symm.trans hv))).1
  simp only [hx, hy, Option.map_some, he]

theorem outputs (bs : Bits) :
    let h : MarkerHeader.Encoded n (system A b) := ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩
    (∃ t, solve n (system A b) h = some (bs,t)) ↔
      ∃ t, LowSearch.solve n (system A b) h = some (bs,t) := by
  have hh := same_output A b
  dsimp only at hh ⊢
  generalize solve _ _ _ = a, LowSearch.solve _ _ _ = u at hh ⊢
  rcases a with _|⟨a,i⟩ <;> rcases u with _|⟨b,j⟩ <;> simp_all

theorem negative_iff :
    (∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some ([true],t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  (outputs A b _).trans (LowSearch.negative_iff A b)

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m,n,A,b⟩,rfl,le_rfl⟩ = some (false :: vector z,t) := by
  obtain ⟨z,⟨hz,he⟩,hu⟩ := LowSearch.witness A b hf
  exact ⟨z,⟨hz,(outputs A b _).mpr he⟩,fun x h ↦ hu x ⟨h.1,(outputs A b _).mp h.2⟩⟩

end FlatnessBits.PlainSearch
