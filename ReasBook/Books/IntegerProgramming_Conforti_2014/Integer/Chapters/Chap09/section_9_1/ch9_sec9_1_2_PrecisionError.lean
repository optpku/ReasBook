/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentReserve

/-! Absolute perturbation estimates for the three row moments in 9.7(2). -/
namespace FlatnessBits.Precision
open Moment
variable {m n : ℕ} {H ε : ℝ}

theorem close3 (hH : 1 ≤ H) (he : ε ≤ 1)
    {x y z a b c : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ H) (hz : |z| ≤ H)
    (ha : |a - x| ≤ ε) (hb : |b - y| ≤ ε) (hc : |c - z| ≤ ε) :
    |a * b * c - x * y * z| ≤ 7 * H ^ 2 * ε := by
  have hn := (abs_nonneg _).trans ha
  have h0 : 0 ≤ H := by linarith
  have hb' : |b| ≤ 2 * H := by
    have := abs_add_le (b-y) y
    rw [sub_add_cancel] at this
    linarith
  have hc' : |c| ≤ 2 * H := by
    have := abs_add_le (c-z) z
    rw [sub_add_cancel] at this
    linarith
  rw [show a*b*c - x*y*z = (a-x)*b*c + x*(b-y)*c + x*y*(c-z) by ring]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  simp only [abs_mul]
  calc
    _ ≤ ε*(2*H)*(2*H) + H*ε*(2*H) + H*H*ε := by gcongr
    _ = _ := by ring

theorem sum_bound {f g : Fin m → ℝ} {B : ℝ} (h : ∀ i, |f i - g i| ≤ B) :
    |∑ i, f i - ∑ i, g i| ≤ (m : ℝ) * B := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem perturb (hH : 1 ≤ H) (he : ε ≤ 1)
    (U V : Matrix (Fin m) (Fin n) ℝ) (s t w v : Fin m → ℝ)
    (hu : ∀ i j, |U i j| ≤ H) (hs : ∀ i, |s i| ≤ H) (hw : ∀ i, |w i| ≤ H)
    (hd : ∀ i j, |V i j - U i j| ≤ ε) (ht : ∀ i, |t i - s i| ≤ ε)
    (hv : ∀ i, |v i - w i| ≤ ε) :
    let B := (m : ℝ) * (7 * H ^ 2 * ε)
    mass t v ≤ mass s w + B ∧
    residue V t v ≤ residue U s w + (n + n * (n : ℝ)) * B := by
  intro B
  have hl (j : Fin n) : |first V t v j - first U s w j| ≤ B :=
    sum_bound (fun i => close3 hH he (hw i) (hs i) (hu i j) (hv i) (ht i) (hd i j))
  have hq (j k : Fin n) : |second V v j k - second U w j k| ≤ B :=
    sum_bound (fun i => close3 hH he (hw i) (hu i j) (hu i k) (hv i) (hd i j) (hd i k))
  constructor
  · have hm : |mass t v - mass s w| ≤ B := by
      simp only [mass,sq,← mul_assoc]
      exact sum_bound (fun i => close3 hH he (hw i) (hs i) (hs i) (hv i) (ht i) (ht i))
    linarith [le_abs_self (mass t v - mass s w)]
  · have h1 := sum_bound (f := fun j => |first V t v j|) (g := fun j => |first U s w j|)
      (fun j => (abs_abs_sub_abs_le _ _).trans (hl j))
    let I : Matrix (Fin n) (Fin n) ℝ := 1
    have h2 := sum_bound
      (f := fun j => ∑ k, |I j k - second V v j k|)
      (g := fun j => ∑ k, |I j k - second U w j k|)
      (fun j => sum_bound (B := B) (fun k => by
        apply (abs_abs_sub_abs_le _ _).trans
        rw [sub_sub_sub_cancel_left,abs_sub_comm]
        exact hq j k))
    unfold residue
    unfold I at h2
    linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2]

end FlatnessBits.Precision
