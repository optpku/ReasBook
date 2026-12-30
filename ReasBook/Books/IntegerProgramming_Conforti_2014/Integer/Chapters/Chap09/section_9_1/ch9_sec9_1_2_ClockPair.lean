/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ClockCall
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoutineRun
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_10

/-! Theorems 9.7(2) and 9.10. Retain the first output as evidence,
pass the copy made by the transfer machine to the second program,
and charge the two clocks, both bounded calls and the transfer. -/
namespace FlatnessBits.ClockPair
open Polynomial FlatnessGeometry

def run (cs ds : List ℕ) (p q : Program) (xs : Bits) : Option (Bits × Bits × ℕ) := do
  let (ys, a) ← ClockCall.call cs p xs
  let (zs, b) := RoutineRun.attach [] ys
  let (out, c) ← ClockCall.call ds q zs
  return (ys, out, a + b + c)

theorem measured (p q : Solver) : ∃ (cs ds : List ℕ) (f : Polynomial ℕ),
    ∀ xs ys zs, p.Produces xs ys → q.Produces ys zs →
    ∃ t, run cs ds p.code q.code xs = some (ys, zs, t) ∧
      ys.length + zs.length < t ∧ t ≤ f.eval xs.length := by
  obtain ⟨cs, a, ha⟩ := ClockCall.compile_solver p
  obtain ⟨ds, b, hb⟩ := ClockCall.compile_solver q
  refine ⟨cs, ds, 3 * a + 2 + b.comp a, ?_⟩
  intro xs ys zs hp hq
  obtain ⟨u, hu, hy, hx⟩ := ha xs ys hp
  obtain ⟨v, hv, hz, hw⟩ := hb ys zs hq
  have hcost := hw.trans (evalMono b (hy.le.trans hx))
  refine ⟨u + (2 * ys.length + 2) + v, ?_, by omega, ?_⟩
  · simp only [run, hu, Option.bind_eq_bind, Option.bind_some, RoutineRun.attached,
      List.nil_append, List.length_nil, Nat.zero_add, hv, Option.pure_def]
  · rw [eval_add, eval_add, eval_mul, eval_ofNat, eval_ofNat, eval_comp]
    omega

theorem certified (p q : Solver) : ∃ (cs ds : List ℕ) (f : Polynomial ℕ), ∀ {n : ℕ},
    RoundingCorrect p n → EllipsoidCorrect q n →
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (interior (rational_matrix_polyhedron A b)).Nonempty →
      IsCompact (rational_matrix_polyhedron A b) →
      ∃ (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)
        (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
          (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
        IsUnit C.det ∧ E (innerMatrix C) a ⊆ rational_matrix_polyhedron A b ∧
        rational_matrix_polyhedron A b ⊆ E C a ∧
        run cs ds p.code q.code (system A b) =
          some (system (innerMatrix C) a, encodeCertificate c, t) ∧
        (system (innerMatrix C) a).length + (encodeCertificate c).length < t ∧
        t ≤ f.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨cs, ds, f, hf⟩ := measured p q
  refine ⟨cs, ds, f.comp (7 * X + 2), ?_⟩
  intro n hr he m A b hi hc
  obtain ⟨M, a, hM, hin, hout, hp⟩ := hr A b hi hc
  obtain ⟨z, hq⟩ := he (innerMatrix M) a (innerMatrix_nonsingular hM)
  obtain ⟨t, ht, hl, hb⟩ := hf _ _ _ hp hq
  refine ⟨M, a, liftCertificate hM hin hout z, t, hM, hin, hout, ?_⟩
  rw [encodeCertificate, liftCertificate_preserves_data]
  refine ⟨ht, hl, hb.trans ?_⟩
  rw [eval_comp, eval_add, eval_mul, eval_ofNat, eval_X, eval_ofNat]
  exact evalMono f (compact_size_bound A b hc)

end FlatnessBits.ClockPair
