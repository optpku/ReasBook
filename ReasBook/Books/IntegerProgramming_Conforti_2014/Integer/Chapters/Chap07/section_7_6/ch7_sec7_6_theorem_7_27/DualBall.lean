/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib.Analysis.LocallyConvex.Separation
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.WeakOptimize

open scoped BigOperators Matrix
section
variable {n : ℕ}

/-- Helper for Theorem 7.27: a continuous linear functional on `Fin n → ℝ` is the dot product
with its values on the standard basis vectors. -/
lemma continuousLinearMap_eq_dotProduct
    (f : (Fin n → ℝ) →L[ℝ] ℝ)
    (x : Fin n → ℝ) :
    f x = (fun i ↦ f (Pi.single i 1)) ⬝ᵥ x := by
  -- Expand `x` in the standard basis and apply linearity coordinatewise.
  calc
    f x = f (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ = ∑ i, f (Pi.single i (x i)) := by rw [map_sum]
    _ = ∑ i, x i * f (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show Pi.single i (x i) = x i • Pi.single i (1 : ℝ) by
        ext j
        by_cases hij : j = i
        · subst hij
          simp
        · simp [Pi.single_eq_of_ne hij]]
      simp
    _ = (fun i ↦ f (Pi.single i 1)) ⬝ᵥ x := by
      simp [dotProduct, mul_comm]

end

namespace Weak727
open EllipsoidCut Matrix EncodingSize
open FixedQuery (realVec)
variable {n : ℕ}

/-- Search for a normal in the Euclidean unit ball with a strict margin. -/
def dual (K : Set (V n)) (q : WeakSeparationQuery n) : Set (V n) :=
  {w | w ⬝ᵥ w ≤ 1 ∧ ∀ x ∈ K, w ⬝ᵥ (x - realVec q.point) ≤ -(q.delta:ℝ)/8}

lemma open_ball_convex (y : V n) (d : ℝ) :
    Convex ℝ {z : V n | (z-y) ⬝ᵥ (z-y) < d^2} := by
  intro x hx z hz a b ha hb he
  let u := x-y
  let v := z-y
  have hx' : u ⬝ᵥ u < d^2 := hx
  have hz' : v ⬝ᵥ v < d^2 := hz
  have hl : a * (u ⬝ᵥ u) + b * (v ⬝ᵥ v) < d^2 := by
    have hs := max_lt hx' hz'
    let m := max (u ⬝ᵥ u) (v ⬝ᵥ v)
    calc
      _ ≤ a * m + b * m := by gcongr; exact le_max_left _ _; exact le_max_right _ _
      _ = m := by rw [← add_mul,he,one_mul]
      _ < _ := hs
  have hv := mul_nonneg (mul_nonneg ha hb) (dot_nonneg (u-v))
  have h₁ := congrArg (fun k => a*k*(u ⬝ᵥ u)) he
  have h₂ := congrArg (fun k => b*k*(v ⬝ᵥ v)) he
  change (a • x + b • z - y) ⬝ᵥ (a • x + b • z - y) < d^2
  rw [show a • x + b • z - y = a • u + b • v by
    unfold u v; rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]]
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul] at hv ⊢
  dsimp only at h₁ h₂
  linarith only [hl,hv,h₁,h₂]

/-- For a point outside the outer neighbourhood, separating the open
Euclidean ball from K gives a normal of length 1/2 with margin δ/4.
Only the proof uses a real separating functional. -/
lemma dual_center {K : Set (V n)} (hc : Convex ℝ K) (q : WeakSeparationQuery n)
    (hout : realVec q.point ∉ near K q.delta) :
    ∃ w : V n, w ⬝ᵥ w ≤ 1/4 ∧ ∀ x ∈ K, w ⬝ᵥ (x - realVec q.point) ≤ -(q.delta:ℝ)/4 := by
  obtain rfl|⟨x₀,h₀⟩ := K.eq_empty_or_nonempty
  · exact ⟨0,by norm_num,by simp⟩
  let y := realVec q.point
  let d := (q.delta:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast q.delta_pos
  let S := {z : V n | (z-y) ⬝ᵥ (z-y) < d^2}
  have hs : IsOpen S := isOpen_lt ((continuous_id.sub continuous_const).dotProduct
    (continuous_id.sub continuous_const)) continuous_const
  have hdis : Disjoint S K := by
    rw [Set.disjoint_left]
    intro x hx hk
    apply hout
    refine ⟨x,hk,?_⟩
    change (y-x) ⬝ᵥ (y-x) ≤ d^2
    rw [← neg_sub x y,neg_dotProduct,dotProduct_neg,neg_neg]
    exact le_of_lt hx
  obtain ⟨f,t,hs₁,hs₂⟩ := geometric_hahn_banach_open (open_ball_convex y d) hs hc hdis
  let b : V n := fun i => f (Pi.single i 1)
  have hf (z : V n) : f z = b ⬝ᵥ z := continuousLinearMap_eq_dotProduct f z
  have hne : b ≠ 0 := by
    intro h
    have ht := (hs₁ y (by simp; positivity)).trans_le (hs₂ _ h₀)
    simp only [hf,h,zero_dotProduct,lt_self_iff_false] at ht
  have hpos : 0 < b ⬝ᵥ b := by
    simpa using EllipsoidCut.positive (Q := (1 : M n)) Matrix.PosDef.one hne
  let r := Real.sqrt (b ⬝ᵥ b)
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr₂ : b ⬝ᵥ b = r^2 := (Real.sq_sqrt hpos.le).symm
  let z := y + (d/(2*r)) • b
  have hz : z ∈ S := by
    change (z-y) ⬝ᵥ (z-y) < d^2
    unfold z
    rw [add_sub_cancel_left,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hr₂]
    field_simp
    nlinarith
  refine ⟨(-1/(2*r)) • b,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hr₂]
    field_simp
    norm_num
  intro x hx
  have hsep := (hs₁ z hz).trans_le (hs₂ x hx)
  unfold z at hsep
  rw [hf,hf,dotProduct_add,dotProduct_smul,smul_eq_mul,hr₂] at hsep
  rw [smul_dotProduct,smul_eq_mul,dotProduct_sub]
  change -1/(2*r) * (b ⬝ᵥ x - b ⬝ᵥ y) ≤ -d/4
  field_simp at hsep ⊢
  linarith

def dualBits (R : ℚ) (q : WeakSeparationQuery n) :=
  rational q.delta + rational R + normBits q.point + 4

lemma dual_scale (R : ℚ) (q : WeakSeparationQuery n) :
    ((2:ℝ)^dualBits R q)⁻¹ ≤ 1/4 ∧
    ((2:ℝ)^dualBits R q)⁻¹ * 2^rational R ≤ (q.delta:ℝ)/16 ∧
    ((2:ℝ)^dualBits R q)⁻¹ * 2^normBits q.point ≤ (q.delta:ℝ)/16 := by
  have h₁ : (1:ℝ) ≤ 2^rational R := one_le_pow₀ (by norm_num)
  have h₂ : (1:ℝ) ≤ 2^normBits q.point := one_le_pow₀ (by norm_num)
  have h₃ : (1:ℝ) ≤ 2^rational q.delta := one_le_pow₀ (by norm_num)
  have ht : ((2:ℝ)^dualBits R q)⁻¹ * (2^rational R * 2^normBits q.point) =
      ((2:ℝ)^rational q.delta)⁻¹ / 16 := by
    unfold dualBits
    rw [pow_add,pow_add,pow_add]
    field_simp
    ring
  have hu := ht.le.trans (div_le_div_of_nonneg_right (rational_bounds q.delta_pos).1 (by norm_num))
  have hv := ht.le.trans (div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ h₃) (by norm_num))
  exact ⟨(le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂)).trans
    (hv.trans (by norm_num)),(mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) h₂) (by positivity)).trans hu,
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₁) (by positivity)).trans hu⟩

lemma half_plus_quarter {u w : V n} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/4)
    (hw : w ⬝ᵥ w ≤ 1/4) (hu : u ∈ ball w r) : u ⬝ᵥ u ≤ 5/8 := by
  have hh : (u-w) ⬝ᵥ (u-w) ≤ (1/4:ℝ)^2 := le_trans hu (pow_le_pow_left₀ hr hr' 2)
  have hl := dot_nonneg ((u-w)-w)
  simp only [sub_dotProduct,dotProduct_sub] at hh hl
  linarith

theorem dual_ball {K : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    (q : WeakSeparationQuery n) (hout : realVec q.point ∉ near K q.delta) :
    ∃ z : V (n+1), ball z ((2^dualBits R q)⁻¹) ⊆
      cylinder (dual K q) ∩ ball 0 (2^0) := by
  obtain ⟨w,hw,hs⟩ := dual_center hK.2.2.1 q hout
  obtain ⟨hr,hr₁,hr₂⟩ := dual_scale R q
  refine ⟨vecCons 0 w,fun u hu => ?_⟩
  obtain ⟨hh,ht⟩ := padded_ball hu
  have hnorm := half_plus_quarter (by positivity) hr hw ht
  refine ⟨⟨hnorm.trans (by norm_num),?_⟩,?_⟩
  · intro x hx
    have hx' : x ⬝ᵥ x ≤ (R:ℝ)^2 := by simpa [ball] using hK.2.2.2 hx
    have hR : 0 < (R:ℝ) := by exact_mod_cast hK.2.1
    have hsq := (Real.sqrt_le_iff.mpr ⟨hR.le,hx'⟩).trans (rational_bounds hK.2.1).2
    have hy := objectives (by positivity) ht (realVec q.point)
    have hx₂ := objectives (by positivity) ht (-x)
    rw [neg_dotProduct,neg_dotProduct,neg_dotProduct,dotProduct_neg,neg_neg] at hx₂
    have hl := (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hr₁
    have hu' := (mul_le_mul_of_nonneg_left (norm_le q.point) (by positivity)).trans hr₂
    have hs' := hs x hx
    rw [dotProduct_sub] at hs' ⊢
    rw [dotProduct_comm x w,dotProduct_comm x (vecTail u)] at hx₂
    rw [dotProduct_comm _ w,dotProduct_comm _ (vecTail u)] at hy
    linarith only [hy,hx₂,hl,hu',hs']
  · have hh' := hh.trans (pow_le_pow_left₀ (by positivity) hr 2)
    have he : u ⬝ᵥ u = (u 0)^2 + vecTail u ⬝ᵥ vecTail u := by
      simp [dotProduct,Fin.sum_univ_succ,vecTail,pow_two]
    simp only [ball,Set.mem_setOf_eq,sub_zero,he,pow_zero]
    linarith

end Weak727
