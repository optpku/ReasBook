/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_51_RepresentativeDomain
public import NumberFields_Keune_2023.Ch4.Proposition_4_56_Ideal
public import Mathlib.Tactic

@[expose] public noncomputable section
open scoped UpperHalfPlane MatrixGroups

namespace NumberField.Quadratic

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1800000 in
private lemma nf_mem (u z x : K) :
    x ∈ nfSpan u z ↔ ∃ a b : ℤ, x = u * ((a : K) * z + b) := by
  unfold nfSpan
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨b, a, h⟩
    refine ⟨a, b, ?_⟩
    simp only [zsmul_eq_mul] at h
    calc
      x = (b : K) * u + (a : K) * (u * z) := h.symm
      _ = u * ((a : K) * z + b) := by ring
  · rintro ⟨a, b, h⟩
    refine ⟨b, a, ?_⟩
    simp only [zsmul_eq_mul]
    rw [h]
    ring

private lemma nf_le (u z v w : K)
    (h₀ : u ∈ nfSpan v w) (h₁ : u * z ∈ nfSpan v w) :
    nfSpan u z ≤ nfSpan v w := by
  unfold nfSpan at *
  apply Submodule.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact h₀
  · exact h₁

set_option maxHeartbeats 1800000 in
private lemma nf_coeff (ι : K →+* ℂ) (z : K) (hz : 0 < (ι z).im)
    (a b c d : ℤ)
    (h : (a : K) * z + b = (c : K) * z + d) :
    a = c ∧ b = d := by
  have hc := congrArg ι h
  simp only [map_add, map_mul, map_intCast] at hc
  have hi := congrArg Complex.im hc
  simp [Complex.mul_im] at hi
  have hacR : (a : ℝ) = (c : ℝ) := by exact_mod_cast hi.resolve_right hz.ne'
  have hac : a = c := by exact_mod_cast hacR
  subst c
  have hbd : (b : K) = (d : K) := add_left_cancel h
  exact ⟨rfl, by exact_mod_cast hbd⟩

private lemma nf_comp (u z v w : K) (a b c d e f : ℤ)
    (h₁ : v * w = u * ((a : K) * z + b))
    (h₀ : v = u * ((c : K) * z + d)) :
    u * (((e * a + f * c : ℤ) : K) * z + ((e * b + f * d : ℤ) : K)) =
      v * ((e : K) * w + f) := by
  calc
    _ = (e : K) * (v * w) + (f : K) * v := by
      rw [h₁, h₀]
      push_cast
      ring
    _ = v * ((e : K) * w + f) := by ring

set_option maxHeartbeats 1800000 in
private lemma nf_det_unit (ι : K →+* ℂ) (z : K) (hz : 0 < (ι z).im)
    (u v w : K) (hu : u ≠ 0) (a b c d e f i k : ℤ)
    (h₁ : v * w = u * ((a : K) * z + b))
    (h₀ : v = u * ((c : K) * z + d))
    (h₁' : u * z = v * ((e : K) * w + f))
    (h₀' : u = v * ((i : K) * w + k)) :
    a * d - b * c = 1 ∨ a * d - b * c = -1 := by
  have htop :
      ((e * a + f * c : ℤ) : K) * z + ((e * b + f * d : ℤ) : K) =
        ((1 : ℤ) : K) * z + ((0 : ℤ) : K) := by
    apply mul_left_cancel₀ hu
    calc
      _ = v * ((e : K) * w + f) := nf_comp u z v w a b c d e f h₁ h₀
      _ = u * z := h₁'.symm
      _ = _ := by simp
  have hbot :
      ((i * a + k * c : ℤ) : K) * z + ((i * b + k * d : ℤ) : K) =
        ((0 : ℤ) : K) * z + ((1 : ℤ) : K) := by
    apply mul_left_cancel₀ hu
    calc
      _ = v * ((i : K) * w + k) := nf_comp u z v w a b c d i k h₁ h₀
      _ = u := h₀'.symm
      _ = _ := by simp
  obtain ⟨h11, h12⟩ := nf_coeff ι z hz (e * a + f * c) (e * b + f * d) 1 0 htop
  obtain ⟨h21, h22⟩ := nf_coeff ι z hz (i * a + k * c) (i * b + k * d) 0 1 hbot
  have hp : (a * d - b * c) * (e * k - f * i) = 1 := by
    calc
      _ = (e * a + f * c) * (i * b + k * d) -
          (e * b + f * d) * (i * a + k * c) := by ring
      _ = 1 := by rw [h11, h12, h21, h22]; norm_num
  have hunit : IsUnit (a * d - b * c) := by
    refine ⟨⟨a * d - b * c, e * k - f * i, hp, ?_⟩, rfl⟩
    rw [mul_comm]
    exact hp
  exact Int.isUnit_iff.mp hunit

set_option maxHeartbeats 1800000 in
private lemma nf_det_nonneg (ι : K →+* ℂ) (z w : K)
    (hw : 0 < (ι w).im) (a b c d : ℤ)
    (h : w * ((c : K) * z + d) = (a : K) * z + b) :
    0 ≤ ((a : ℝ) * d - b * c) * (ι z).im := by
  have hc := congrArg ι h
  simp only [map_add, map_mul, map_intCast] at hc
  have hr := congrArg Complex.re hc
  have hi := congrArg Complex.im hc
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  have hid :
      ((a : ℝ) * d - b * c) * (ι z).im =
        (ι w).im * (((c : ℝ) * (ι z).re + d) ^ 2 +
          ((c : ℝ) * (ι z).im) ^ 2) := by
    linear_combination ((c : ℝ) * (ι z).im) * hr -
      ((c : ℝ) * (ι z).re + d) * hi
  rw [hid]
  exact mul_nonneg hw.le (add_nonneg (sq_nonneg _) (sq_nonneg _))

set_option maxHeartbeats 1800000 in
private lemma nf_denom_ne_zero (ι : K →+* ℂ) (z : K)
    (hz : 0 < (ι z).im) (a b c d : ℤ)
    (hd : a * d - b * c = 1) : (c : K) * z + d ≠ 0 := by
  intro h
  have h' : (c : K) * z + d = ((0 : ℤ) : K) * z + ((0 : ℤ) : K) := by
    simpa using h
  obtain ⟨hc, hd'⟩ := nf_coeff ι z hz c d 0 0 h'
  rw [hc, hd'] at hd
  norm_num at hd

private lemma nf_action (g : SL(2, ℤ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) =
      ((g 0 0 : ℂ) * (τ : ℂ) + g 0 1) /
        ((g 1 0 : ℂ) * (τ : ℂ) + g 1 1) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma nf_action_eq (ι : K →+* ℂ) (z : K) (hz : 0 < (ι z).im)
    (g : SL(2, ℤ)) :
    ι (((g 0 0 : K) * z + g 0 1) / ((g 1 0 : K) * z + g 1 1)) =
      ((g • (⟨ι z, hz⟩ : ℍ) : ℍ) : ℂ) := by
  rw [nf_action]
  simp only [map_div₀, map_add, map_mul, map_intCast]

set_option maxHeartbeats 1800000 in
lemma nf_orbit (ι : K →+* ℂ) (z w : K)
    (hz : 0 < (ι z).im) (hw : 0 < (ι w).im)
    (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (he : nfSpan u z = nfSpan v w) :
    (⟨ι w, hw⟩ : ℍ) ∈ MulAction.orbit (SL(2, ℤ)) (⟨ι z, hz⟩ : ℍ) := by
  have h₁ : v * w ∈ nfSpan u z := by
    rw [he]
    exact Submodule.subset_span (by simp)
  have h₀ : v ∈ nfSpan u z := by
    rw [he]
    exact Submodule.subset_span (by simp)
  have h₁' : u * z ∈ nfSpan v w := by
    rw [← he]
    exact Submodule.subset_span (by simp)
  have h₀' : u ∈ nfSpan v w := by
    rw [← he]
    exact Submodule.subset_span (by simp)
  obtain ⟨a, b, hab⟩ := (nf_mem u z (v * w)).mp h₁
  obtain ⟨c, d, hcd⟩ := (nf_mem u z v).mp h₀
  obtain ⟨e, f, hef⟩ := (nf_mem v w (u * z)).mp h₁'
  obtain ⟨i, k, hik⟩ := (nf_mem v w u).mp h₀'
  have hcross : w * ((c : K) * z + d) = (a : K) * z + b := by
    apply mul_left_cancel₀ hu
    calc
      _ = (u * ((c : K) * z + d)) * w := by ring
      _ = v * w := by rw [← hcd]
      _ = _ := hab
  have hd : a * d - b * c = 1 := by
    rcases nf_det_unit ι z hz u v w hu a b c d e f i k hab hcd hef hik with h | h
    · exact h
    · have hn := nf_det_nonneg ι z w hw a b c d hcross
      have hcast : (a : ℝ) * d - b * c = -1 := by exact_mod_cast h
      rw [hcast] at hn
      linarith
  have hden : (c : K) * z + d ≠ 0 := by
    intro h
    apply hv
    rw [hcd, h, mul_zero]
  have hw' : w = ((a : K) * z + b) / ((c : K) * z + d) :=
    (eq_div_iff hden).mpr hcross
  let g : SL(2, ℤ) :=
    ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using hd⟩
  refine ⟨g, ?_⟩
  apply UpperHalfPlane.ext
  change ((g • (⟨ι z, hz⟩ : ℍ) : ℍ) : ℂ) = ι w
  rw [← nf_action_eq ι z hz g]
  change ι (((a : K) * z + b) / ((c : K) * z + d)) = ι w
  exact congrArg ι hw'.symm

set_option maxHeartbeats 1800000 in
lemma nf_shift (ι : K →+* ℂ) (z : K) (hz : 0 < (ι z).im)
    (u : K) (hu : u ≠ 0) (g : SL(2, ℤ)) :
    ∃ v w : K, v ≠ 0 ∧
      ι w = ((g • (⟨ι z, hz⟩ : ℍ) : ℍ) : ℂ) ∧
      nfSpan u z = nfSpan v w := by
  let a : ℤ := g 0 0
  let b : ℤ := g 0 1
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  have hd : a * d - b * c = 1 := by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    exact h
  have hdK : (a : K) * d - b * c = 1 := by exact_mod_cast hd
  have hden : (c : K) * z + d ≠ 0 := nf_denom_ne_zero ι z hz a b c d hd
  let v : K := u * ((c : K) * z + d)
  let w : K := ((a : K) * z + b) / ((c : K) * z + d)
  have hv : v ≠ 0 := mul_ne_zero hu hden
  have h₀ : v = u * ((c : K) * z + d) := rfl
  have h₁ : v * w = u * ((a : K) * z + b) := by
    dsimp only [v, w]
    field_simp
  refine ⟨v, w, hv, nf_action_eq ι z hz g, ?_⟩
  apply le_antisymm
  · apply nf_le
    · apply (nf_mem v w u).mpr
      refine ⟨-c, a, ?_⟩
      push_cast
      calc
        u = u * ((a : K) * d - b * c) := by rw [hdK, mul_one]
        _ = -(c : K) * (v * w) + (a : K) * v := by
          rw [h₁, h₀]
          ring
        _ = v * (-(c : K) * w + a) := by ring
    · apply (nf_mem v w (u * z)).mpr
      refine ⟨d, -b, ?_⟩
      push_cast
      calc
        u * z = u * z * ((a : K) * d - b * c) := by rw [hdK, mul_one]
        _ = (d : K) * (v * w) + -(b : K) * v := by
          rw [h₁, h₀]
          ring
        _ = v * ((d : K) * w + -(b : K)) := by ring
  · apply nf_le
    · exact (nf_mem u z v).mpr ⟨c, d, h₀⟩
    · exact (nf_mem u z (v * w)).mpr ⟨a, b, h₁⟩

end NumberField.Quadratic
