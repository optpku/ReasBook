/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionLevel

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Polynomial Columns AxisCost MomentBatch RationalGrid EncodingSize

theorem entry {k : ℕ} {q : ℚ} (h : q ∈ scalars k) :
    EncodingSize.rational q ≤ 2 * k.size + 1 := by
  have hh := GridSize.scalar_height h
  unfold ReducedSize.height at hh
  rw [rational_eq]
  omega

theorem matrix_trial {k : ℕ} {M : Shape n}
    (h : M ∈ (vectors (vectors (scalars k) n) n).map Matrix.of) :
    rational_matrix_encoding_size M ≤ n * (n * (2 * k.size + 1)) := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact matrix_bound _ fun i j => entry ((vectors_mem _ _).mp ((vectors_mem _ _).mp hu i) j)

def volumeOf (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (c : Candidate m n) :=
  MomentCode.size A b c.1 c.2.2.1 c.2.2.2 + rational_matrix_encoding_size c.2.1

theorem records : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)),
    ∀ k ≤ level A b hi hc, ∀ c ∈ trials r d k,
      volumeOf A b c ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := stop
  let z := X * (2 * p + 1)
  refine ⟨X + (X * z + z) + z + X * z,?_⟩
  intro r d A b hi hc k hk c hm
  obtain ⟨h1,h2⟩ := List.mem_product.mp hm
  obtain ⟨h3,h4⟩ := List.mem_product.mp h2
  obtain ⟨h5,h6⟩ := List.mem_product.mp h4
  let L := rational_linear_system_encoding_size A b
  have hd : d ≤ L := DirectionCharge.dimension A b hc
  have hr : r ≤ L := (vector_size_ge b).trans (Nat.le_add_left _ _)
  have h : k.size ≤ p.eval L := (Nat.size_le_size hk).trans (hp A b hi hc)
  have hl : 2 * k.size + 1 ≤ 2 * p.eval L + 1 := by omega
  have hv : d * (2 * k.size + 1) ≤ z.eval L := by
    simp only [z,eval_mul,eval_add,eval_X,eval_one,eval_ofNat]
    exact Nat.mul_le_mul hd hl
  have hw : r * (2 * k.size + 1) ≤ z.eval L := by
    simp only [z,eval_mul,eval_add,eval_X,eval_one,eval_ofNat]
    exact Nat.mul_le_mul hr hl
  have ha := (vector_bound c.2.2.1 (fun i => entry ((vectors_mem _ _).mp h5 i))).trans hv
  have hb := (vector_bound c.2.2.2 (fun i => entry ((vectors_mem _ _).mp h6 i))).trans hw
  have hu := (matrix_trial h1).trans (Nat.mul_le_mul hd hv)
  have ht := (matrix_trial h3).trans (Nat.mul_le_mul hd hv)
  simp only [eval_add,eval_mul,eval_X]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add hu ha)) hb) ht

end FlatnessBits.Precision
