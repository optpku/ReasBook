/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PeakSize

/-! Every integral point in a compact rational polyhedron has polynomial
encoding size. No assumption on the dimension of the affine hull is needed. -/
namespace FlatnessBits.PointEncoding
open Polynomial PeakSize
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem coordinate (hc : IsCompact (rational_matrix_polyhedron A b)) (i : Fin n)
    (x : Fin n → ℝ) (hx : x ∈ rational_matrix_polyhedron A b) :
    |x i| ≤ (2 : ℝ) ^ peak (VertexList.points A b) := by
  let c := (2 : ℝ) ^ peak (VertexList.points A b)
  let H : Set (Fin n → ℝ) := {y | |y i| ≤ c}
  have he : Set.extremePoints ℝ (rational_matrix_polyhedron A b) ⊆ H := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := VertexList.covers A b y hy
    change |(z i : ℝ)| ≤ (2 : ℝ) ^ peak (VertexList.points A b)
    exact_mod_cast coordinates A b z hz i
  have hv : Convex ℝ H := by
    intro u hu v hv a b ha hb hab
    change |a * u i + b * v i| ≤ c
    calc
      _ ≤ |a * u i| + |b * v i| := abs_add_le _ _
      _ = a * |u i| + b * |v i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * c + b * c := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hv hb)
      _ = c := by rw [← add_mul, hab, one_mul]
  have hf : IsClosed H := isClosed_le (continuous_apply i).abs continuous_const
  rw [← closure_convexHull_extremePoints hc (OuterGeometry.convex_polyhedron A b)] at hx
  exact closure_minimal (convexHull_min he hv) hf hx

theorem entry (hc : IsCompact (rational_matrix_polyhedron A b))
    (z : IntegralPointCertificate (rational_matrix_polyhedron A b)) (i : Fin n) :
    EncodingSize.integer (z.1 i) ≤ peak (VertexList.points A b) + 2 := by
  let k := peak (VertexList.points A b)
  have h : |(z.1 i : ℝ)| ≤ (2 : ℝ) ^ k := coordinate A b hc i _ z.2
  have hn : (z.1 i).natAbs ≤ 2 ^ k := by
    have h' : ((z.1 i).natAbs : ℝ) ≤ (2 : ℝ) ^ k := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact h
    exact_mod_cast h'
  have ht : (z.1 i).natAbs.size ≤ k + 1 := Nat.size_le.mpr
    (lt_of_le_of_lt hn (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)))
  rw [EncodingSize.integer_eq]
  exact Nat.add_le_add_right ht 1

theorem uniform : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ z : IntegralPointCertificate (rational_matrix_polyhedron A b),
      EncodingSize.integerVector z.1 ≤ p.eval (VertexBudget.size A b) := by
  obtain ⟨p, hp⟩ := PeakSize.polynomial
  refine ⟨X * (p + 2), ?_⟩
  intro m n A b hc z
  rw [EncodingSize.integerVector_eq_sum, eval_mul, eval_X, eval_add, eval_ofNat]
  calc
    _ ≤ ∑ _i : Fin n, (peak (VertexList.points A b) + 2) :=
      Finset.sum_le_sum fun i _ ↦ entry A b hc z i
    _ = n * (peak (VertexList.points A b) + 2) := by simp
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.add_le_add_right (hp A b) _)

end FlatnessBits.PointEncoding
