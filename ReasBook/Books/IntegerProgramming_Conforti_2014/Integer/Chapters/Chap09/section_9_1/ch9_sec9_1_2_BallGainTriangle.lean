/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BallGainCover

/-! Changing the unit ball coordinates preserves the row constraints and
the absolute determinant. Only the lower triangular part is needed. -/
namespace FlatnessBits.BallGain
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ}
open InnerProductSpace

def Lower {K : Type} [Zero K] (B : Matrix (Fin n) (Fin n) K) :=
  ∀ i j, i < j → B i j = 0

theorem triangular (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, Lower L ∧ (∀ j, 0 ≤ L j j) ∧
      L * Lᵀ = B * Bᵀ := by
  let f := fun i => (WithLp.toLp 2 (B i) : EuclideanSpace ℝ (Fin n))
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let e := gramSchmidtOrthonormalBasis hn f
  let T := Matrix.of fun i j => (e.repr (f i)) j
  have ht : Lower T := fun _ _ h => gramSchmidtOrthonormalBasis_inv_triangular' hn f h
  have he : T * Tᵀ = B * Bᵀ := by
    ext i j
    have h := e.repr.inner_map_map (f j) (f i)
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial,star_trivial] at h
    exact h
  let L := Matrix.of fun i j => if T j j < 0 then -T i j else T i j
  refine ⟨L,?_,?_,?_⟩
  · intro i j h
    simp [L,ht i j h]
  · intro j
    simp only [L,Matrix.of_apply]
    split <;> linarith
  · rw [← he]
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,L,Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    split <;> ring

theorem preserve (B L : Matrix (Fin n) (Fin n) ℝ) (hg : L * Lᵀ = B * Bᵀ) :
    |L.det| = |B.det| ∧ ∀ (R : Matrix (Fin m) (Fin n) ℝ) (i : Fin m),
    euclideanNorm ((R * L) i) = euclideanNorm ((R * B) i) := by
  constructor
  · have e := congrArg Matrix.det hg
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_transpose] at e
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rwa [sq_abs,sq_abs,sq,sq]
  · intro R i
    have e : (R * L) * (R * L)ᵀ = (R * B) * (R * B)ᵀ := by
      rw [Matrix.transpose_mul,Matrix.transpose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc R L,Matrix.mul_assoc R B,hg]
    apply (sq_eq_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).mp
    rw [← dotProduct_self_eq_euclideanNorm_sq,← dotProduct_self_eq_euclideanNorm_sq]
    exact congrArg (fun M => M i i) e

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (B : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)

theorem reduce (h : directAffineEuclideanBall B c ⊆ rational_matrix_polyhedron A b)
    (hd : B.det ≠ 0) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, Lower L ∧ (∀ j, 0 < L j j) ∧
      directAffineEuclideanBall L c ⊆ rational_matrix_polyhedron A b ∧ L.det = |B.det| := by
  obtain ⟨L,hl,hp,hg⟩ := triangular B
  obtain ⟨he,hr⟩ := preserve (m := m) B L hg
  have hd' : L.det = ∏ i, L i i := Matrix.det_of_lowerTriangular _ (fun i j hij => hl i j hij)
  have h0 : 0 ≤ L.det := hd'.symm ▸ Finset.prod_nonneg (fun i _ => hp i)
  rw [abs_of_nonneg h0] at he
  refine ⟨L,hl,?_,?_,he⟩
  · intro j
    apply lt_of_le_of_ne (hp j)
    intro hj
    have hz : L.det = 0 := hd'.trans (Finset.prod_eq_zero (Finset.mem_univ j) hj.symm)
    exact hd (abs_eq_zero.mp (he.symm.trans hz))
  · rw [BallCut.feasible_iff] at h ⊢
    dsimp only at h ⊢
    intro i
    rw [hr]
    exact h i

end FlatnessBits.BallGain
