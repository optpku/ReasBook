/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Example_1_59_Units
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import NumberFields_Keune_2023.Ch16.Proposition_16_55_GaussianLambda
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Lemma 16.56 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace GaussianInt

def unitsMapToQuotLambdaCubed :
    GaussianIntˣ →* (GaussianInt ⧸ Ideal.span {NumberField.gaussianLambda ^ 3})ˣ :=
  Units.map (Ideal.Quotient.mk (Ideal.span {NumberField.gaussianLambda ^ 3})).toMonoidHom

/-- The residue class of a unit under `unitsMapToQuotLambdaCubed` is the reduction of its
underlying element of `ℤ[i]`, matching `Ideal.rootsOfUnityMapQuot_apply` in the number-field
case. -/
theorem unitsMapToQuotLambdaCubed_apply (ζ : GaussianIntˣ) :
    ((unitsMapToQuotLambdaCubed ζ :
        (GaussianInt ⧸ Ideal.span {NumberField.gaussianLambda ^ 3})ˣ) :
        GaussianInt ⧸ Ideal.span {NumberField.gaussianLambda ^ 3}) =
      Ideal.Quotient.mk (Ideal.span {NumberField.gaussianLambda ^ 3}) (ζ : GaussianInt) :=
  rfl

set_option maxHeartbeats 1200000 in

theorem existsUnique_mul_congr_mod_lambda_cube (α : GaussianInt)
    (hα : ¬ NumberField.gaussianLambda ∣ α) :
    ∃! ζ : GaussianIntˣ,
      NumberField.gaussianLambda ^ 3 ∣ (ζ : GaussianInt) * α - 1 := by
  let L : GaussianInt := ⟨1, 1⟩
  let C : GaussianInt := ⟨-2, 2⟩
  have hl : L ∣ NumberField.gaussianLambda := by
    exact ⟨1, by decide⟩
  have hl' : NumberField.gaussianLambda ∣ L := by
    exact ⟨1, by decide⟩
  have hc : L ^ 3 = C := by decide
  have powdvd {x y : GaussianInt} (h : x ∣ y) : x ^ 3 ∣ y ^ 3 := by
    obtain ⟨w, rfl⟩ := h
    exact ⟨w ^ 3, mul_pow _ _ _⟩
  have hcl : C ∣ NumberField.gaussianLambda ^ 3 := hc ▸ powdvd hl
  have hlc : NumberField.gaussianLambda ^ 3 ∣ C := hc ▸ powdvd hl'
  have ge (x y : GaussianInt) (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    change a = c at hr
    change b = d at hi
    subst c
    subst d
    rfl
  have mre (x y : GaussianInt) : (x * y).re = x.re * y.re - x.im * y.im := by
    simp [Zsqrtd.re_mul]
    ring
  have mim (x y : GaussianInt) : (x * y).im = x.re * y.im + x.im * y.re := by
    rfl
  have sre (x y : GaussianInt) : (x - y).re = x.re - y.re := rfl
  have sim (x y : GaussianInt) : (x - y).im = x.im - y.im := rfl
  have ltest (z : GaussianInt) : L ∣ z ↔ z.re % 2 = z.im % 2 := by
    constructor
    · rintro ⟨w, rfl⟩
      rw [mre, mim]
      change (1 * w.re - 1 * w.im) % 2 = (1 * w.im + 1 * w.re) % 2
      omega
    · intro h
      refine ⟨⟨(z.re + z.im) / 2, (z.im - z.re) / 2⟩, ge _ _ ?_ ?_⟩
      · rw [mre]
        change z.re = 1 * ((z.re + z.im) / 2) - 1 * ((z.im - z.re) / 2)
        omega
      · rw [mim]
        change z.im = 1 * ((z.im - z.re) / 2) + 1 * ((z.re + z.im) / 2)
        omega
  have ctest (z : GaussianInt) : C ∣ z ↔ z.re % 2 = 0 ∧ (z.re + z.im) % 4 = 0 := by
    constructor
    · rintro ⟨w, rfl⟩
      rw [mre, mim]
      change ((-2) * w.re - 2 * w.im) % 2 = 0 ∧
        ((-2) * w.re - 2 * w.im + ((-2) * w.im + 2 * w.re)) % 4 = 0
      omega
    · rintro ⟨hx, hxy⟩
      refine ⟨⟨(z.im - z.re) / 4, -(z.re + z.im) / 4⟩, ge _ _ ?_ ?_⟩
      · rw [mre]
        change z.re = (-2) * ((z.im - z.re) / 4) - 2 * (-(z.re + z.im) / 4)
        omega
      · rw [mim]
        change z.im = (-2) * (-(z.re + z.im) / 4) + 2 * ((z.im - z.re) / 4)
        omega
  let U0 : GaussianIntˣ := ⟨⟨1, 0⟩, ⟨1, 0⟩, by decide, by decide⟩
  let U1 : GaussianIntˣ := ⟨⟨-1, 0⟩, ⟨-1, 0⟩, by decide, by decide⟩
  let U2 : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  let U3 : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩
  have casesU (u : GaussianIntˣ) : u = U0 ∨ u = U1 ∨ u = U2 ∨ u = U3 := by
    let x : GaussianInt := ↑u
    let y : GaussianInt := ↑(u⁻¹)
    have hxy : x * y = 1 := by simp [x, y]
    let A : ℤ := x.re ^ 2 + x.im ^ 2
    let B : ℤ := y.re ^ 2 + y.im ^ 2
    have hAB : A * B = 1 := by
      calc
        A * B = (x * y).re ^ 2 + (x * y).im ^ 2 := by
          dsimp only [A, B]
          rw [mre, mim]
          ring
        _ = 1 := by rw [hxy]; decide
    have hA0 : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hB0 : 0 ≤ B := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hBn : B ≠ 0 := by
      intro h
      simp [h] at hAB
    have hBle : 1 ≤ B := by omega
    have hAle := mul_le_mul_of_nonneg_left hBle hA0
    rw [mul_one, hAB] at hAle
    have hAn : A ≠ 0 := by
      intro h
      simp [h] at hAB
    have hA : x.re ^ 2 + x.im ^ 2 = 1 := show A = 1 by omega
    have small (t : ℤ) (ht : t ^ 2 ≤ 1) : t = -1 ∨ t = 0 ∨ t = 1 := by
      by_contra! h
      rcases (show t ≤ -2 ∨ 2 ≤ t by omega) with hn | hp
      · nlinarith [mul_nonneg (show 0 ≤ -t - 2 by omega) (show 0 ≤ -t + 2 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ t - 2 by omega) (show 0 ≤ t + 2 by omega)]
    have hx := small x.re (by linarith [sq_nonneg x.im])
    have hy := small x.im (by linarith [sq_nonneg x.re])
    rcases hx with hr | hr | hr <;> rcases hy with hi | hi | hi <;> norm_num [hr, hi] at hA
    all_goals
      first
      | exact Or.inl (Units.ext (ge x (U0 : GaussianInt) hr hi))
      | exact Or.inr (Or.inl (Units.ext (ge x (U1 : GaussianInt) hr hi)))
      | exact Or.inr (Or.inr (Or.inl (Units.ext (ge x (U2 : GaussianInt) hr hi))))
      | exact Or.inr (Or.inr (Or.inr (Units.ext (ge x (U3 : GaussianInt) hr hi))))
  let a : ℤ := α.re
  let b : ℤ := α.im
  have hab : a % 2 ≠ b % 2 := fun h => hα (dvd_trans hl' ((ltest α).mpr h))
  let P (z : GaussianInt) : Prop := NumberField.gaussianLambda ^ 3 ∣ z * α - 1
  have test (r i : ℤ) : P ⟨r, i⟩ ↔
      (r * a - i * b - 1) % 2 = 0 ∧ (r * a - i * b - 1 + (r * b + i * a)) % 4 = 0 := by
    have hh (z : GaussianInt) : NumberField.gaussianLambda ^ 3 ∣ z ↔ C ∣ z :=
      ⟨dvd_trans hcl, dvd_trans hlc⟩
    dsimp only [P]
    rw [hh, ctest, sre, sim, mre, mim]
    change ((r * a - i * b - 1) % 2 = 0 ∧
      (r * a - i * b - 1 + (r * b + i * a - 0)) % 4 = 0) ↔ _
    rw [sub_zero]
  let p : Prop := a % 2 = 1 ∧ (a + b) % 4 = 1
  let q : Prop := a % 2 = 1 ∧ (a + b) % 4 = 3
  let r : Prop := b % 2 = 1 ∧ (a - b) % 4 = 1
  let s : Prop := b % 2 = 1 ∧ (a - b) % 4 = 3
  have t0 : P ↑U0 ↔ p := by
    change P ⟨1, 0⟩ ↔ p
    rw [test]
    simp only [p, one_mul, zero_mul, sub_zero, add_zero]
    omega
  have t1 : P ↑U1 ↔ q := by
    change P ⟨-1, 0⟩ ↔ q
    rw [test]
    simp only [q, neg_one_mul, zero_mul, sub_zero, add_zero]
    omega
  have t2 : P ↑U2 ↔ r := by
    change P ⟨0, 1⟩ ↔ r
    rw [test]
    simp only [r, one_mul, zero_mul, zero_sub, zero_add]
    omega
  have t3 : P ↑U3 ↔ s := by
    change P ⟨0, -1⟩ ↔ s
    rw [test]
    simp only [s, neg_one_mul, zero_mul, zero_sub, zero_add, neg_neg]
    omega
  have cover : p ∨ q ∨ r ∨ s := by
    dsimp only [p, q, r, s]
    omega
  have uniq (u v : GaussianIntˣ) (hu : P ↑u) (hv : P ↑v) : u = v := by
    rcases casesU u with eu | eu | eu | eu <;> subst u
    all_goals
      rcases casesU v with ev | ev | ev | ev <;> subst v
    all_goals
      first
      | rfl
      | exfalso
        simp only [t0, t1, t2, t3, p, q, r, s] at hu hv
        omega
  change ∃! u : GaussianIntˣ, P ↑u
  rcases cover with hp | hq | hr | hs
  · exact ⟨U0, t0.mpr hp, fun u hu => uniq u U0 hu (t0.mpr hp)⟩
  · exact ⟨U1, t1.mpr hq, fun u hu => uniq u U1 hu (t1.mpr hq)⟩
  · exact ⟨U2, t2.mpr hr, fun u hu => uniq u U2 hu (t2.mpr hr)⟩
  · exact ⟨U3, t3.mpr hs, fun u hu => uniq u U3 hu (t3.mpr hs)⟩

theorem unitsMapToQuotLambdaCubed_injective : Function.Injective unitsMapToQuotLambdaCubed := by
  intro u v huv
  let I : Ideal GaussianInt := Ideal.span ({NumberField.gaussianLambda ^ 3} : Set GaussianInt)
  have hq : Ideal.Quotient.mk I (u : GaussianInt) = Ideal.Quotient.mk I (v : GaussianInt) := by
    exact congrArg Units.val huv
  have hm : (u : GaussianInt) - (v : GaussianInt) ∈ I := by
    exact Ideal.Quotient.eq.mp hq
  have hd : NumberField.gaussianLambda ^ 3 ∣ (u : GaussianInt) - (v : GaussianInt) := by
    simpa only [I, Ideal.mem_span_singleton] using hm
  have hn : ¬ NumberField.gaussianLambda ∣ (1 : GaussianInt) := by
    let L : GaussianInt := ⟨1, 1⟩
    have hl : L ∣ NumberField.gaussianLambda := by
      exact ⟨1, by decide⟩
    intro h
    obtain ⟨w, hw⟩ := dvd_trans hl h
    have hre : (L * w).re = w.re - w.im := by
      simp [L, Zsqrtd.re_mul]
      ring
    have him : (L * w).im = w.im + w.re := by
      simp [L, Zsqrtd.im_mul]
    have hrw := congrArg (fun z : GaussianInt => z.re) hw
    have hiw := congrArg (fun z : GaussianInt => z.im) hw
    change (1 : ℤ) = (L * w).re at hrw
    change (0 : ℤ) = (L * w).im at hiw
    rw [hre] at hrw
    rw [him] at hiw
    omega
  have hv : ¬ NumberField.gaussianLambda ∣ (↑(v⁻¹) : GaussianInt) := by
    intro h
    apply hn
    simpa using dvd_mul_of_dvd_left h (v : GaussianInt)
  obtain ⟨w, _, hw⟩ := GaussianInt.existsUnique_mul_congr_mod_lambda_cube (↑(v⁻¹)) hv
  have hvv : (v : GaussianInt) * (↑(v⁻¹) : GaussianInt) = 1 := by simp
  have hu' : NumberField.gaussianLambda ^ 3 ∣ (u : GaussianInt) * (↑(v⁻¹) : GaussianInt) - 1 := by
    simpa only [sub_mul, hvv] using dvd_mul_of_dvd_left hd (↑(v⁻¹) : GaussianInt)
  have hv' : NumberField.gaussianLambda ^ 3 ∣ (v : GaussianInt) * (↑(v⁻¹) : GaussianInt) - 1 := by
    rw [hvv, sub_self]
    exact dvd_zero _
  exact (hw u hu').trans (hw v hv').symm

end GaussianInt
