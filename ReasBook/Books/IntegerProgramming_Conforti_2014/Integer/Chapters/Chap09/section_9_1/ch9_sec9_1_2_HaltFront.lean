/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltEllipsoid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerFront

namespace FlatnessBits.HaltFront
open SystemReader Polynomial FlatnessGeometry
open MarkerFront (Ready read ready)

def complete (k : ℕ) (r : Option (Option (Bits × ℕ) × ℕ)) (h : Ready k r) : Option (Bits × ℕ) :=
  match r with
  | some (some (y,c),t) => do
    let a := RoutineRun.attach [] y
    let (z,v) ← HaltEllipsoid.onTape k false a.1 (by
      simp only [a,RoutineRun.attached,List.nil_append]
      exact h y c t rfl)
    return (z,t+a.2+v)
  | _ => none

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) := complete k (read k xs h) (ready k xs h)


theorem complete_eq : complete = MarkerFront.complete := by
  unfold complete MarkerFront.complete
  rw [HaltEllipsoid.onTape_eq]
  rfl

theorem run_eq : run = MarkerFront.run := by
  unfold run MarkerFront.run
  rw [complete_eq]

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
      run d (system A b) ⟨⟨m,d,A,b⟩,rfl,le_rfl⟩ = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  rw [run_eq]
  exact MarkerFront.certified d

end FlatnessBits.HaltFront
