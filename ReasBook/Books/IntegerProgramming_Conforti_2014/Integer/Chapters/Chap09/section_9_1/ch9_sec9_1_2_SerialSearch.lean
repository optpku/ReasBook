/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SerialReplay

namespace FlatnessBits.ReplayAdapter

abbrev serial : Backend := ⟨SerialReplay.replay, SerialReplay.relative⟩

end FlatnessBits.ReplayAdapter

namespace FlatnessBits.SerialSearch
open SystemReader Polynomial

open SharedMarkerSearch (amp)

def solve := @ReplaySearch.solve ReplayAdapter.serial
theorem certified (k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ z w q,
    solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, w) ∧
    FrameEntry.solve k (system A b) ⟨⟨m, k, A, b⟩, rfl, le_rfl⟩ = some (TapeReplay.encode z, q) ∧
    TapeEnd.valid A b z ∧ (system A b).length + (TapeReplay.encode z).length < w ∧
    w ≤ amp k q ∧ w + (TapeReplay.encode z).length ≤ f.eval (rational_linear_system_encoding_size A b) := by
  exact @ReplaySearch.certified ReplayAdapter.serial k

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Only the instruction subtotal is allowed to change. -/
theorem same_output :
    let h : MarkerHeader.Encoded n (system A b) := ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩
    (solve n (system A b) h).map Prod.fst = (RawSearch.solve n (system A b) h).map Prod.fst := by
  obtain ⟨_, hf⟩ := certified n
  obtain ⟨_, hg⟩ := RawSearch.certified n
  obtain ⟨x, t, u, hx, hu, _⟩ := hf A b
  obtain ⟨y, s, v, hy, hv, _⟩ := hg A b
  have he := (Prod.mk.inj (Option.some.inj (hu.symm.trans hv))).1
  simp only [hx, hy, Option.map_some, he]

theorem negative_iff :
    (∃ t, solve n (system A b) ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩ = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) := by
  obtain ⟨_, hp⟩ := certified n
  obtain ⟨a, t, _, ht, _, ha, _⟩ := hp A b
  cases a with
  | none => exact iff_of_true ⟨t, ht⟩ ha
  | some x =>
    have hf : contains_integral_point (rational_matrix_polyhedron A b) :=
      contains_integral_point_iff.mpr ⟨x, ha⟩
    simp [ht, TapeReplay.encode, hf]

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, solve n (system A b) ⟨⟨m, n, A, b⟩, rfl, le_rfl⟩ = some (false :: vector z, t) := by
  obtain ⟨_, hp⟩ := certified n
  obtain ⟨a, t, _, ht, _, ha, _⟩ := hp A b
  cases a with
  | none => exact ((negative_iff A b).mp ⟨t, ht⟩ hf).elim
  | some x =>
    refine ⟨x, ⟨ha, t, ht⟩, ?_⟩
    rintro z ⟨_, u, hu⟩
    exact vector_injective (List.cons.inj (Prod.mk.inj (Option.some.inj
      (hu.symm.trans ht))).1).2

end FlatnessBits.SerialSearch
