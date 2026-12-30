/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionWitness

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Polynomial Columns EncodingSize
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem uniform_limit : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    IsCompact (rational_matrix_polyhedron U v) →
    limit U v ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := InitialCenter.uniform
  refine ⟨3 * (7 + (p.comp (X + X) + 2) * 6 * 8) + 4,?_⟩
  intro r d U v hc
  have h := (hp U v).trans (evalMono p (Nat.add_le_add_right (DirectionCharge.dimension U v hc)
    (rational_linear_system_encoding_size U v)))
  simp only [limit,places,bits,eval_mul,eval_add,eval_ofNat,eval_comp,eval_X]
  omega

theorem vector_bound {k : ℕ} (x : Fin n → ℚ) (h : ∀ i, EncodingSize.rational (x i) ≤ k) :
    rationalVector x ≤ n * k := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem matrix_bound {k : ℕ} (D : Shape n) (h : ∀ i j, EncodingSize.rational (D i j) ≤ k) :
    rational_matrix_encoding_size D ≤ n * (n * k) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => vector_bound (D i) (h i))

theorem compact_size : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    (interior (rational_matrix_polyhedron U v)).Nonempty →
    IsCompact (rational_matrix_polyhedron U v) →
    ∃ (D : Shape d) (a : Fin d → ℚ) (z : Fin r → ℚ),
      IsUnit D.det ∧ accepts z U v D⁻¹ D a = true ∧
      MomentCode.size U v D⁻¹ a z + rational_matrix_encoding_size D ≤
        p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := uniform_limit
  obtain ⟨q,hq⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  let t := X * (X * p)
  refine ⟨X + (q.comp t + X * p) + X * p + t,?_⟩
  intro r d U v hi hc
  obtain ⟨D,a,z,hd,he,hD,ha,hz⟩ := witness U v hi hc
  refine ⟨D,a,z,hd,he,?_⟩
  let L := rational_linear_system_encoding_size U v
  have hr : r ≤ L := (vector_size_ge v).trans (Nat.le_add_left _ _)
  have hn : d ≤ L := DirectionCharge.dimension U v hc
  have hl : limit U v ≤ p.eval L := hp U v hc
  have h1 : rational_matrix_encoding_size D ≤ t.eval L := by
    simp only [t,eval_mul,eval_X]
    exact (matrix_bound D hD).trans (Nat.mul_le_mul hn (Nat.mul_le_mul hn hl))
  have h2 := (hq d D hd).trans (evalMono q h1)
  have h3 := (vector_bound a ha).trans (Nat.mul_le_mul hn hl)
  have h4 := (vector_bound z hz).trans (Nat.mul_le_mul hr hl)
  simp only [eval_add,eval_comp,eval_mul,eval_X]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add h2 h3)) h4) h1

end FlatnessBits.Precision
