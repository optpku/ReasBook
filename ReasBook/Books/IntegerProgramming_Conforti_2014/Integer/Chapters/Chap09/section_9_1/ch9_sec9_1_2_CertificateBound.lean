/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PointCharge

/-! Output length in Theorem 9.7(2). This uniform estimate applies to
every admissible point or direction, even when the dimension varies. -/
namespace FlatnessBits.CertificateBound
open Polynomial

theorem point : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ z : IntegralPointCertificate (rational_matrix_polyhedron A b),
    EncodingSize.integerVector z.1 ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := PointEncoding.uniform
  refine ⟨p.comp (X + X), ?_⟩
  intro m n A b hc z
  rw [eval_comp, eval_add, eval_X]
  exact (hp A b hc z).trans (evalMono p (Nat.add_le_add_right (DirectionCharge.dimension A b hc) _))

theorem encoded : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
      (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
    (encodeCertificate c).length ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := point
  obtain ⟨q, hq⟩ := DirectionCharge.uniform
  refine ⟨2 * (p + q) + 1, ?_⟩
  intro m n A b hi hc c
  simp only [eval_add, eval_mul, eval_one, eval_ofNat]
  cases c with
  | inl z =>
    change (false :: vector z.1).length ≤ _
    rw [List.length_cons, RestoreSize.vector_bits]
    have := hp A b hc z
    omega
  | inr d =>
    change (true :: vector d.1).length ≤ _
    rw [List.length_cons, RestoreSize.vector_bits]
    have := hq A b hi hc d
    omega

end FlatnessBits.CertificateBound
