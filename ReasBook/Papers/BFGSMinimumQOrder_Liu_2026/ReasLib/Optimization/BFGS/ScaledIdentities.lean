/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace BFGS.Sextic.Calc
variable (a c t u v D d z n b : ℝ)

/-- D and d are normalized odd coordinates. n is the next even coordinate. -/
theorem intersection (hn : n = c * t * a ^ 6) (hb : b = t * a ^ 3 * d)
    (hD : D * (1 - u * v * n ^ 5) = 1 - c ^ 2 * t * u * a ^ 10)
    (hd : d = D + c ^ 3 * t ^ 2 * u * a ^ 15) (hz : z * d = c * (1 + v * t * a ^ 3 * D * n ^ 2)) :
    b - u * n ^ 3 = t * a ^ 3 * D ∧ b * z * a ^ 3 - n = v * n ^ 3 * (b - u * n ^ 3) ∧
    b - t * a ^ 3 = u * n ^ 2 * (b * z * a ^ 3 - a) := by
  have e : b - u * n ^ 3 = t * a ^ 3 * D := by rw [hb, hn, hd]; ring
  have f : b * z * a ^ 3 - n = v * n ^ 3 * (b - u * n ^ 3) := by
    rw [e, hb, show t * a ^ 3 * d * z * a ^ 3 = t * a ^ 6 * (z * d) by ring, hz, hn]
    ring
  refine ⟨e, f, ?_⟩
  rw [show b * z * a ^ 3 = n + v * n ^ 3 * (t * a ^ 3 * D) by rw [← e]; linear_combination f,
    show b = t * a ^ 3 * D + u * n ^ 3 by linear_combination e]
  have h := hD
  rw [hn] at h ⊢
  linear_combination t * a ^ 3 * h

theorem quotients (hn : n = c * t * a ^ 6) (D₃ d₃ z₃ : ℝ)
    (hD₃ : D₃ = (u * v * c ^ 5 * t ^ 5 * a ^ 27 - c ^ 2 * t * u * a ^ 7) / (1 - u * v * n ^ 5))
    (hD : D = 1 + a ^ 3 * D₃) (hd₃ : d₃ = D₃ + c ^ 3 * t ^ 2 * u * a ^ 12)
    (hd : d = 1 + a ^ 3 * d₃) (hz₃ : z₃ = c * (v * t * D * n ^ 2 - d₃) / d)
    (hz : z = c + a ^ 3 * z₃) (h0 : 1 - u * v * n ^ 5 ≠ 0) (hd0 : d ≠ 0) :
    D * (1 - u * v * n ^ 5) = 1 - c ^ 2 * t * u * a ^ 10 ∧ d = D + c ^ 3 * t ^ 2 * u * a ^ 15 ∧
      z * d = c * (1 + v * t * a ^ 3 * D * n ^ 2) := by
  rw [eq_div_iff h0] at hD₃
  rw [eq_div_iff hd0] at hz₃
  refine ⟨?_, by rw [hd, hd₃, hD]; ring, ?_⟩
  · rw [hD]
    rw [hn] at hD₃ ⊢
    linear_combination a ^ 3 * hD₃
  · rw [hz]
    linear_combination a ^ 3 * hz₃ + c * hd

theorem even_y (x y X Y V Y₃ : ℝ)
    (hx : x = 1 - a ^ 3 * X) (hy : y = a ^ 2 * V)
    (he : Y = x ^ 4 + 9 * x ^ 2 * y ^ 2 + 10 * y ^ 4 - 30 * a * x * y ^ 4 + 384 * a * y * (x ^ 2 + y ^ 2) ^ 2)
    (hf : Y₃ = -X * (x ^ 3 + x ^ 2 + x + 1) + 9 * x ^ 2 * a * V ^ 2 + 10 * a ^ 5 * V ^ 4 - 30 * a ^ 6 * x * V ^ 4 +
      384 * V * (x ^ 2 + y ^ 2) ^ 2) :
    Y = 1 + a ^ 3 * Y₃ := by
  rw [he, hf]
  rw [hy]
  linear_combination (x ^ 3 + x ^ 2 + x + 1) * hx

theorem odd_x (x y X L L₃ V₃ d₃ H H₃ : ℝ)
    (hx : x = a ^ 3 * L) (hy : y = 1 + a ^ 3 * V₃) (hd : d = 1 + a ^ 3 * d₃) (hL : L = c + a ^ 3 * L₃)
    (he : X = 4 * x ^ 3 * y + 6 * x * y ^ 3 - 6 * (t * a ^ 3 * d) * y ^ 5 + 384 * (t * a ^ 3 * d) * x * (x ^ 2 + y ^ 2) ^ 2)
    (hf : H = 4 * a ^ 6 * L ^ 3 * y + 6 * L * y ^ 3 - 6 * t * d * y ^ 5 + 384 * t * d * a ^ 3 * L * (x ^ 2 + y ^ 2) ^ 2)
    (hg : H₃ = 4 * a ^ 3 * L ^ 3 * y + 6 * (L₃ * y ^ 3 + c * V₃ * (y ^ 2 + y + 1)) -
      6 * t * (d₃ * y ^ 5 + V₃ * (y ^ 4 + y ^ 3 + y ^ 2 + y + 1)) + 384 * t * d * L * (x ^ 2 + y ^ 2) ^ 2) :
    X = a ^ 3 * H ∧ H = 6 * (c - t) + a ^ 3 * H₃ := by
  constructor
  · rw [he, hf, hx]; ring
  · rw [hf, hg]
    linear_combination 6 * y ^ 3 * hL - 6 * t * y ^ 5 * hd +
      (6 * c * (y ^ 2 + y + 1) - 6 * t * (y ^ 4 + y ^ 3 + y ^ 2 + y + 1)) * hy

theorem line_one (X Y U V Y₃ z₃ F : ℝ)
    (hy : Y = 1 + a ^ 3 * Y₃) (hz : z = c + a ^ 3 * z₃)
    (hf : F = Y₃ + z * X - t ^ 4 * a ^ 5 * d ^ 4 * (z * a ^ 3 * U + V) - z₃ - u * c ^ 2 * t ^ 2 * a ^ 6 +
      t * a ^ 2 * d * z * (z + u * c ^ 2 * t ^ 2 * a ^ 9)) (hc : c = 1 + a ^ 3 * F) :
    (1 - t * a ^ 5 * d * z) * (z + u * c ^ 2 * t ^ 2 * a ^ 9) = z * a ^ 3 * X + Y - t ^ 4 * a ^ 8 * d ^ 4 * (z * a ^ 3 * U + V) := by
  linear_combination hz - hy + hc + a ^ 3 * hf

theorem line_two (U V W B H H₃ d₃ D₃ F R G : ℝ)
    (hn : n = c * t * a ^ 6) (ho : U = a ^ 3 * H) (hh : H = 6 * (c - t) + a ^ 3 * H₃)
    (hd : d = 1 + a ^ 3 * d₃) (hD : D = 1 + a ^ 3 * D₃) (hc : c = 1 + a ^ 3 * F)
    (hr : R = d ^ 4 * (H₃ + u * c ^ 2 * t ^ 2 * a ^ 6 * V) + d₃ * (d ^ 3 + d ^ 2 + d + 1) * 6 * (c - t) -
      c ^ 4 * a ^ 6 * (W + u * n ^ 2 * B) - D * c ^ 3 * v * a ^ 3)
    (hg : G = (6 * F + R - 6 * (1 - t) * (D₃ * c ^ 2 + F * (c + 1))) / (D * c ^ 2))
    (hu : u = t * (6 * (1 - t) + a ^ 3 * G)) (h0 : D * c ^ 2 ≠ 0) :
    a ^ 3 * D * c ^ 2 * (u + v * n) = t * (d ^ 4 * (U + u * n ^ 2 * V) - c ^ 4 * a ^ 12 * (W + u * n ^ 2 * B)) := by
  rw [eq_div_iff h0] at hg
  have eq : D * c ^ 2 = 1 + a ^ 3 * (D₃ * c ^ 2 + F * (c + 1)) := by
    linear_combination c ^ 2 * hD + (c + 1) * hc
  have eq' : D * c ^ 2 * u = t * (6 * (c - t) + a ^ 3 * R) := by
    linear_combination D * c ^ 2 * hu + t * a ^ 3 * hg + t * 6 * (1 - t) * eq - t * 6 * hc
  rw [show a ^ 3 * D * c ^ 2 * (u + v * n) = a ^ 3 * (D * c ^ 2 * u) + a ^ 3 * D * c ^ 2 * v * n by ring, eq', hr, ho, hh, hn]
  linear_combination -a ^ 3 * t * 6 * (c - t) * (d ^ 3 + d ^ 2 + d + 1) * hd

end BFGS.Sextic.Calc
