/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.ScaledGradient
import Book.TwoSteps
import ReasLib.Optimization.BFGS.ScaledIdentities

open scoped EuclideanSpace
noncomputable section
namespace BFGS.Sextic

def evenArg (a t : ℝ) : Triple := (a, 1, t * a ^ 2)
def oddArg (a z b : ℝ) : Triple := (b, z * a ^ 3, 1)

variable (a c t u v D d z n b : ℝ)
variable (P : Inverse)

theorem even_grad (h : P.GoodAt (evenArg a t)) :
    gradient sextic (P.pt (evenArg a t)) = !₂[a, t * a ^ 3] := by
  rw [P.grad h]
  ext i
  fin_cases i <;> simp [evenArg, vec]
  ring

theorem odd_grad (h : P.GoodAt (oddArg a z b)) :
    gradient sextic (P.pt (oddArg a z b)) = b • oddDir a z := P.grad h

theorem spans (h1 : b - t * a ^ 3 = u * n ^ 2 * (b * z * a ^ 3 - a))
    (h2 : b * z * a ^ 3 - n = v * n ^ 3 * (b - u * n ^ 3)) (h3 : b * z * a ^ 3 ≠ a) (h4 : b ≠ u * n ^ 3) :
    (!₂[n, u * n ^ 3] : Space 2) ∈ Submodule.span ℝ {b • oddDir a z - !₂[a, t * a ^ 3]} ∧
    oddDir n v ∈ Submodule.span ℝ {(!₂[n, u * n ^ 3] : Space 2) - b • oddDir a z} := by
  have hr : b • oddDir a z - !₂[a, t * a ^ 3] = (b * z * a ^ 3 - a) • (!₂[1, u * n ^ 2] : Space 2) := by
    ext i
    fin_cases i <;> simp [oddDir]
    · ring
    · linear_combination h1
  have hs : (!₂[n, u * n ^ 3] : Space 2) - b • oddDir a z = (u * n ^ 3 - b) • oddDir n v := by
    ext i
    fin_cases i <;> simp [oddDir]
    linear_combination -h2
  rw [hr, hs, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · refine ⟨n / (b * z * a ^ 3 - a), ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr h3)]
    ext i
    fin_cases i <;> simp
    ring
  · exact ⟨(u * n ^ 3 - b)⁻¹, inv_smul_smul₀ (sub_ne_zero.mpr h4.symm) _⟩

theorem dot₁ (X Y U V : ℝ) (hn : n = c * t * a ^ 6) (hb : b = t * a ^ 3 * d)
    (h1 : b - t * a ^ 3 = u * n ^ 2 * (b * z * a ^ 3 - a))
    (eq : (1 - t * a ^ 5 * d * z) * (z + u * c ^ 2 * t ^ 2 * a ^ 9) = z * a ^ 3 * X + Y - t ^ 4 * a ^ 8 * d ^ 4 * (z * a ^ 3 * U + V)) :
    inner ℝ (oddDir a z)
      ((b • vec (z * a ^ 3, 1) - b ^ 4 • vec (U, V)) - (a • vec (1, t * a ^ 2) - a ^ 4 • vec (X, Y))) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [oddDir, Fin.isValue, Matrix.cons_val_zero, vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    mul_one, RCLike.inner_apply, conj_trivial, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hn, hb] at h1
  rw [hb]
  linear_combination h1 - a ^ 4 * eq

theorem dot₂ (U V W B : ℝ) (hn : n = c * t * a ^ 6) (hb : b = t * a ^ 3 * d)
    (h1 : b - u * n ^ 3 = t * a ^ 3 * D) (h2 : b * z * a ^ 3 - n = v * n ^ 3 * (b - u * n ^ 3))
    (eq : a ^ 3 * D * c ^ 2 * (u + v * n) = t * (d ^ 4 * (U + u * n ^ 2 * V) - c ^ 4 * a ^ 12 * (W + u * n ^ 2 * B))) :
    inner ℝ (vec (1, u * n ^ 2))
      ((n • vec (1, u * n ^ 2) - n ^ 4 • vec (W, B)) - (b • vec (z * a ^ 3, 1) - b ^ 4 • vec (U, V))) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [vec, Fin.isValue, Matrix.cons_val_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hb, hn] at h1 h2 ⊢
  rw [hn] at eq
  linear_combination -h2 - (u + v * (c * t * a ^ 6)) * (c * t * a ^ 6) ^ 2 * h1 - t ^ 3 * a ^ 12 * eq

theorem link_of_equations (C : ℝ) (hn : n = c * t * a ^ 6) (hb : b = t * a ^ 3 * d)
    (hD : D * (1 - u * v * n ^ 5) = 1 - c ^ 2 * t * u * a ^ 10)
    (hd : d = D + c ^ 3 * t ^ 2 * u * a ^ 15) (hz : z * d = c * (1 + v * t * a ^ 3 * D * n ^ 2))
    (h3 : b * z * a ^ 3 ≠ a) (h4 : b ≠ u * n ^ 3) (h5 : b ≠ 0)
    (hp : P.GoodAt (evenArg a t)) (hq : P.GoodAt (oddArg a z b)) (hr : P.GoodAt (evenArg n u))
    (e1 : (1 - t * a ^ 5 * d * z) * (z + u * c ^ 2 * t ^ 2 * a ^ 9) =
      z * a ^ 3 * (P.rem (evenArg a t)).1 + (P.rem (evenArg a t)).2 -
        t ^ 4 * a ^ 8 * d ^ 4 * (z * a ^ 3 * (P.rem (oddArg a z b)).1 + (P.rem (oddArg a z b)).2))
    (e2 : a ^ 3 * D * c ^ 2 * (u + v * n) = t * (d ^ 4 * ((P.rem (oddArg a z b)).1 + u * n ^ 2 * (P.rem (oddArg a z b)).2) -
      c ^ 4 * a ^ 12 * ((P.rem (evenArg n u)).1 + u * n ^ 2 * (P.rem (evenArg n u)).2)))
    (size : 3 / 4 * |a| ≤ ‖P.pt (evenArg a t)‖ ∧ ‖P.pt (evenArg a t)‖ ≤ 2 * |a|)
    (err1 : Estimate C ‖P.pt (evenArg a t)‖ ‖P.pt (oddArg a z b)‖ (t * ‖P.pt (evenArg a t)‖ ^ 3))
    (err2 : Estimate C ‖P.pt (evenArg a t)‖ ‖P.pt (evenArg n u)‖
      (‖P.pt (oddArg a z b)‖ * ‖P.pt (evenArg a t)‖ ^ 3)) :
    Link C a t z n u v (P.pt (evenArg a t)) (P.pt (oddArg a z b)) (P.pt (evenArg n u)) := by
  obtain ⟨l1, l2, l3⟩ := Calc.intersection a c t u v D d z n b hn hb hD hd hz
  have hspan := spans a t u v z n b l3 l2 h3 h4
  have gp := even_grad a t P hp
  have gq := odd_grad a z b P hq
  have gr := even_grad n u P hr
  refine ⟨by rw [gp]; rfl, by rw [gp]; rfl, ⟨b, h5, gq⟩, gr, ?_, ?_, ?_, ?_, size, err1, err2⟩
  · rw [gq, real_inner_smul_left, P.point_eq hq, P.point_eq hp]
    exact mul_eq_zero_of_right _ (dot₁ a c t u d z n b _ _ _ _ hn hb l3 e1)
  · rw [P.grad hr, real_inner_smul_left, P.point_eq hr, P.point_eq hq]
    exact mul_eq_zero_of_right _ (dot₂ a c t u v D d z n b _ _ _ _ hn hb l1 l2 e2)
  · rw [gp, gq, gr]; exact hspan.1
  · rw [gr, gq]; exact hspan.2

end BFGS.Sextic
