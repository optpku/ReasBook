/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.LinkGeometry

open Filter Topology
noncomputable section
namespace BFGS.Sextic

def length (p : Params) := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

@[fun_prop] theorem length_continuous : Continuous length := by unfold length; fun_prop
theorem length_eq (p : Params) : ‖vec p‖ = length p := by
  simp [vec, length, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem norm_pt (P : Inverse) (x : Triple) : ‖P.pt x‖ = |x.1| * length (P.f x) := by
  rw [Inverse.pt, norm_smul, length_eq, Real.norm_eq_abs]

def normCoeff (a U V : ℝ) (p : Params) :=
  (U * (p.1 + 1) + a * V ^ 2) / (length p + 1)

theorem norm_expansion {a U V : ℝ} {p : Params}
    (hx : p.1 = 1 + a ^ 3 * U) (hy : p.2 = a ^ 2 * V) :
    length p = 1 + a ^ 3 * normCoeff a U V p := by
  have h : length p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hp : length p + 1 ≠ 0 := by unfold length; positivity
  unfold normCoeff
  rw [← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hp]
  rw [hy] at h
  linear_combination h + (p.1 + 1) * hx

theorem odd_expansion {a L M : ℝ} {p : Params}
    (hx : p.1 = a ^ 3 * L) (hy : p.2 = 1 + a ^ 3 * M) :
    length p = 1 + a ^ 3 * normCoeff a M (a * L) p.swap := by
  have hh := norm_expansion (p := p.swap) (a := a) (V := a * L) hy
    (show p.1 = a ^ 2 * (a * L) by rw [hx]; ring)
  rw [← hh]
  simp only [length, Prod.fst_swap, Prod.snd_swap, add_comm]

private theorem estimate_of_diff {K a r y u scale delta : ℝ}
    (_hK : 0 < K) (hr : 3 / 4 * |a| ≤ r) (hs : 0 ≤ scale)
    (hd : y - u = scale * a ^ 3 * delta) (hu : scale ≤ 2 * u)
    (hb : |delta| ≤ K) (hk : 8 * K * r ^ 3 ≤ 1 / 2) : Estimate (8 * K) r y u := by
  have hp : 0 ≤ r := le_trans (by positivity) hr
  have h0 : 0 ≤ u := by linarith
  have h3 : |a|^3 ≤ 4 * r ^ 3 := by
    linarith [pow_le_pow_left₀ (show 0 ≤ 3 / 4 * |a| by positivity) hr 3, pow_nonneg hp 3]
  have hle : |y - u| ≤ 8 * K * r ^ 3 * u := by
    rw [hd, abs_mul, abs_mul, abs_pow, abs_of_nonneg hs]
    calc
      _ ≤ 2 * u * (4 * r ^ 3) * K := by gcongr
      _ = _ := by ring
  have ⟨h1, h2⟩ := abs_le.mp (hle.trans (mul_le_mul_of_nonneg_right hk h0))
  exact ⟨by linarith, by linarith, hle⟩

def diff₁ (A B A₃ B₃ d₃ : ℝ) := d₃ * B + B₃ - A₃ * (A ^ 2 + A + 1)
def diff₂ (A B C A₃ B₃ C₃ d₃ F : ℝ) := F * C + C₃ - (d₃ * B + B₃) * A ^ 3 - A₃ * (A ^ 2 + A + 1)

theorem pair_error {a t d c b n A B C A₃ B₃ C₃ d₃ F K : ℝ}
    (hK : 0 < K) (ht : 0 < t) (hd0 : 0 < d) (hc0 : 0 < c)
    (ha : A = 1 + a ^ 3 * A₃) (hb : B = 1 + a ^ 3 * B₃) (hc : C = 1 + a ^ 3 * C₃)
    (hd : d = 1 + a ^ 3 * d₃) (hf : c = 1 + a ^ 3 * F) (h1 : b = t * a ^ 3 * d) (h2 : n = c * t * a ^ 6)
    (hu : 3 / 4 ≤ A) (hv : 1 ≤ 2 * A ^ 3) (hw : 1 ≤ 2 * d * B * A ^ 3)
    (h3 : |diff₁ A B A₃ B₃ d₃| ≤ K) (h4 : |diff₂ A B C A₃ B₃ C₃ d₃ F| ≤ K)
    (hk : 8 * K * (|a| * A) ^ 3 ≤ 1 / 2) :
    Estimate (8 * K) (|a| *A) (|b| *B) (t * (|a| *A) ^ 3) ∧
    Estimate (8 * K) (|a| *A) (|n| *C) (|b| *B * (|a| *A) ^ 3) := by
  have hr : 3 / 4 * |a| ≤ |a| *A := by rw [mul_comm]; gcongr
  have hbb : |b| = t * |a|^3 * d := by rw [h1, abs_mul, abs_mul, abs_pow, abs_of_pos ht, abs_of_pos hd0]
  have hnn : |n| = c * t * |a|^6 := by rw [h2, abs_mul, abs_mul, abs_pow, abs_of_pos ht, abs_of_pos hc0]
  rw [hbb, hnn]
  have he : d * B = 1 + a ^ 3 * (d₃ * B + B₃) := by linear_combination B * hd + hb
  have ha3 : A ^ 3 = 1 + a ^ 3 * A₃ * (A ^ 2 + A + 1) := by linear_combination (A ^ 2 + A + 1) * ha
  constructor
  · refine estimate_of_diff (scale := t * |a|^3) hK hr (by positivity) ?_ ?_ h3 hk
    · unfold diff₁
      linear_combination t * |a|^3 * (he - ha3)
    · linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ t * |a|^3)]
  · refine estimate_of_diff (scale := t * |a|^6) hK hr (by positivity) ?_ ?_ h4 hk
    · unfold diff₂
      linear_combination t * |a|^6 * (C * hf + hc - A ^ 3 * he - ha3)
    · linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ t * |a|^6)]

end BFGS.Sextic
