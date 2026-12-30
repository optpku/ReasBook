/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FramedSearch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualDecision

/-! Bitwise agreement on all inputs, including malformed words. The time
components differ because the framed reader performs additional transfers. -/
namespace FlatnessBits.FramedDecision
open TapeEnd

theorem same (xs : Bits) :
    (FramedSearch.run xs).map Prod.fst = (ResidualDecision.run xs).map Prod.fst := by
  cases hs : SystemReader.decode xs with
  | none =>
    rw [(ResidualDecision.malformed xs).mpr hs, FramedSearch.run,
      (DescentInput.malformed xs).mpr hs]
    rfl
  | some s =>
    have hx := (SystemReader.decode_iff _ _).mp hs
    subst xs
    obtain ⟨m, n, A, b⟩ := s
    obtain ⟨_, hd⟩ := DescentInput.textbook n
    obtain ⟨e, t, he, _⟩ := hd A b
    obtain ⟨_, hp⟩ := ResidualSearch.process n
    obtain ⟨a, u, hu, _⟩ := hp A b he
    obtain ⟨_, hq⟩ := FramedSearch.bound n
    obtain ⟨v, hv, _⟩ := hq e a u hu
    rw [SystemReader.Input.encode, FramedSearch.run, ResidualDecision.run, he]
    simp only [Option.bind_eq_bind, Option.bind_some, hv, hu, Option.pure_def, Option.map_some]

theorem malformed (xs : Bits) :
    FramedSearch.run xs = none ↔ SystemReader.decode xs = none := by
  rw [← ResidualDecision.malformed]
  have h := same xs
  cases ha : FramedSearch.run xs <;> cases hb : ResidualDecision.run xs <;> simp_all

theorem output (xs ys : Bits) :
    (∃ t, FramedSearch.run xs = some (ys, t)) ↔
    (∃ u, ResidualDecision.run xs = some (ys, u)) := by
  have convert (v : Option (Bits × ℕ)) :
      (∃ t, v = some (ys, t)) ↔ v.map Prod.fst = some ys := by
    rcases v with _ | ⟨z, t⟩ <;> simp
  rw [convert, convert, same]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem negative_iff :
    (∃ t, FramedSearch.run (system A b) = some ([true], t)) ↔
      ¬ contains_integral_point (rational_matrix_polyhedron A b) :=
  (output _ _).trans (ResidualDecision.negative_iff A b)

theorem witness (hf : contains_integral_point (rational_matrix_polyhedron A b)) :
    ∃! z : Fin n → ℤ, Int.cast ∘ z ∈ rational_matrix_polyhedron A b ∧
      ∃ t, FramedSearch.run (system A b) = some (false :: vector z, t) := by
  simp only [output]
  exact ResidualDecision.witness A b hf

end FlatnessBits.FramedDecision
