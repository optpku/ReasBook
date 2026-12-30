/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CompactDescent
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CanonicalInput

/-! Read an emitted child system, check its column count and descend
on that very word. The subtotal adds the canonical reader and compact
descent receipts. The dimension guard and host control are external. -/
namespace FlatnessBits.CompactChild
open LiftPath Polynomial

def run (n : ℕ) (xs : Bits) : Option (Answer n × ℕ) := do
  let (s, t) ← CanonicalInput.decode xs
  if h : s.n = n then
    let (a, u) ← CompactDescent.run s.A s.b xs
    return (h ▸ a, t + u)
  else none

theorem wrong_dimension {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℚ)
    (b : Fin m → ℚ) (h : k ≠ n) : run n (system A b) = none := by
  obtain ⟨_, hp⟩ := CanonicalInput.encoded
  obtain ⟨_, ht, _⟩ := hp ⟨m, k, A, b⟩
  rw [SystemReader.Input.encode] at ht
  simp [run, ht, h]

theorem malformed (n : ℕ) (xs : Bits) (h : SystemReader.decode xs = none) :
    run n xs = none := by
  rw [← CanonicalInput.agrees, Option.map_eq_none_iff] at h
  simp [run, h]

theorem certified (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ a t, run n (system A b) = some (a, t) ∧ Valid A b a ∧
      t + size a ≤ p.eval (system A b).length := by
  obtain ⟨p, hp⟩ := CanonicalInput.encoded
  obtain ⟨q, hq⟩ := CompactDescent.certified n
  refine ⟨p + q, ?_⟩
  intro m A b hc
  obtain ⟨t, ht, bt⟩ := hp ⟨m, n, A, b⟩
  obtain ⟨a, u, hu, ha, bu⟩ := hq A b hc
  simp only [SystemReader.Input.encode] at ht bt
  refine ⟨a, t + u, ?_, ha, ?_⟩
  · simp [run, ht, hu]
  · rw [eval_add, Nat.add_assoc]
    exact Nat.add_le_add bt (bu.trans (evalMono _ (by rw [system_length]; omega)))

end FlatnessBits.CompactChild
