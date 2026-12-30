/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CompactChild

/-! Recover the two exact charges at a compact-child handoff, in
particular when the encoded child came from the witness box. -/
namespace FlatnessBits.CompactChild
open LiftPath

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem execution {d : ℕ}
    (hd : CanonicalInput.decode (system A b) = some (⟨m, n, A, b⟩, d)) :
    run n (system A b) =
      (CompactDescent.run A b (system A b)).map (fun z ↦ (z.1, d + z.2)) := by
  cases hc : CompactDescent.run A b (system A b) <;> simp [run, hd, hc]

theorem trace {a : Answer n} {t : ℕ} (h : run n (system A b) = some (a, t)) :
    ∃ d u, CanonicalInput.decode (system A b) = some (⟨m, n, A, b⟩, d) ∧
      CompactDescent.run A b (system A b) = some (a, u) ∧ t = d + u := by
  obtain ⟨_, hp⟩ := CanonicalInput.encoded
  obtain ⟨d, hd, _⟩ := hp ⟨m, n, A, b⟩
  rw [execution A b hd] at h
  obtain ⟨⟨x, u⟩, hx, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨d, u, hd, hx, rfl⟩

end FlatnessBits.CompactChild
