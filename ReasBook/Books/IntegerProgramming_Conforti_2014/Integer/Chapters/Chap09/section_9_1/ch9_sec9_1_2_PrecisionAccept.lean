/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionFloor

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Columns
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem accept (D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ) (hw : ∀ i, 0 ≤ w i) :
    let R := A.map (Rat.castHom ℝ)
    let V := D.map (Rat.castHom ℝ)
    let s := (fun i => (b i : ℝ)) - R *ᵥ (fun j => (a j : ℝ))
    let z := fun i => (w i : ℝ)
    IsUnit V.det ∧ (∀ i, euclideanNorm ((R * V) i) ≤ s i) ∧ residue (R * V) s z < 1 ∧
      mass s z + (n + 1 : ℝ) * residue (R * V) s z < n + 1 →
    IsUnit D.det ∧ accepts w A b D⁻¹ D a = true := by
  intro R V t z h
  let s := b - A *ᵥ a
  have hdet : IsUnit D.det := by
    have he : IsUnit V.det := h.1
    rw [isUnit_iff_ne_zero] at he ⊢
    intro h0
    apply he
    rw [show V.det = Rat.castHom ℝ D.det from ((Rat.castHom ℝ).map_det D).symm,h0,map_zero]
  have es : (fun i => (s i : ℝ)) = t := by
    ext i
    simp [s,t,R,Matrix.mulVec,dotProduct]
  refine ⟨hdet,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · simp only [AxisInner.result,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨Matrix.nonsing_inv_mul D hdet,fun i => ?_⟩
    have hn : euclideanNorm (((A * D).map (Rat.castHom ℝ)) i) ≤ (s i : ℝ) := by
      rw [Matrix.map_mul,show (s i : ℝ) = _ from congrFun es i]
      exact h.2.1 i
    have hr0 := (euclideanNorm_nonneg _).trans hn
    have he := (sq_le_sq₀ (euclideanNorm_nonneg _) hr0).mpr hn
    rw [← dotProduct_self_eq_euclideanNorm_sq] at he
    refine ⟨show 0 ≤ s i by exact_mod_cast hr0,?_⟩
    apply (Rat.cast_le (K := ℝ)).mp
    simpa [s,dotProduct] using he
  · apply cast_check (A * D) s w hw
    dsimp only
    rw [Matrix.map_mul,es]
    exact h.2.2

def places := 7 + (bits A b * 6) * 8
def limit := 3 * places A b + 4

theorem dyadic (x : ℝ) (hx : |x| ≤ cap A b ^ 6) :
    |(down (places A b) x : ℝ) - x| ≤ mesh (cap A b ^ 6) ∧
    EncodingSize.rational (down (places A b) x) ≤ limit A b := by
  have he : (2:ℝ) ^ places A b = 128 * (cap A b ^ 6) ^ 8 := by
    rw [places,pow_add,pow_mul,pow_mul,cap]
    norm_num
  constructor
  · have h := down_error (places A b) x
    rwa [he] at h
  · apply down_size
    apply hx.trans
    unfold cap
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by unfold places; omega)

end FlatnessBits.Precision
