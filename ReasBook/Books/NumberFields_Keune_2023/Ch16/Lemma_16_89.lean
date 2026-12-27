/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Definition_16_88
public import NumberFields_Keune_2023.Ch16.Proposition_16_55_GaussianLambda

/-! # Lemma 16.58 · Keune, *Number Fields* -/

@[expose] public section

namespace GaussianInt

theorem existsUnique_primary_exponents_mod_lambda_seven
    (α : GaussianInt) (hα : IsPrimary α) :
    ∃! jk : Fin 4 × Fin 4,
      NumberField.gaussianLambda ^ 7 ∣
        α - (1 + NumberField.gaussianLambda ^ 3) ^ jk.1.val *
          (1 + NumberField.gaussianLambda ^ 4) ^ jk.2.val := by
  let L : GaussianInt := NumberField.gaussianLambda
  let g : Fin 4 × Fin 4 → GaussianInt := fun p => (1 + L ^ 3) ^ p.1.val * (1 + L ^ 4) ^ p.2.val
  change ∃! p : Fin 4 × Fin 4, L ^ 7 ∣ α - g p
  have hd : L ^ 3 ∣ α - 1 := hα
  obtain ⟨β, hβ⟩ := hd
  have hab : α = 1 + L ^ 3 * β := calc
    α = 1 + (α - 1) := by ring
    _ = _ := by rw [hβ]
  rcases β with ⟨x, y⟩
  let r : Fin 4 := ⟨(x % 4).toNat, by omega⟩
  let s : Fin 4 := ⟨(y % 4).toNat, by omega⟩
  let B (a b : Fin 4) : GaussianInt := ⟨(a.val : ℤ), (b.val : ℤ)⟩
  let Q : GaussianInt := ⟨x / 4, y / 4⟩
  have hr : (r.val : ℤ) = x % 4 := by
    dsimp only [r]
    omega
  have hs : (s.val : ℤ) = y % 4 := by
    dsimp only [s]
    omega
  have hx : x = (r.val : ℤ) + 4 * (x / 4) := by omega
  have hy : y = (s.val : ℤ) + 4 * (y / 4) := by omega
  have h4 : (4 : GaussianInt) = ⟨4, 0⟩ := by decide
  have hsplit : (⟨x, y⟩ : GaussianInt) = B r s + 4 * Q := by
    ext <;> simp [B, Q, h4] <;> omega
  have hfour : L ^ 4 = -(4 : GaussianInt) := by
    dsimp only [L]
    decide
  let A : GaussianInt := 1 + L ^ 3 * B r s
  have hdiff : α - A = L ^ 7 * (-Q) := by
    rw [hab, hsplit]
    dsimp only [A]
    calc
      _ = L ^ 3 * (4 * Q) := by ring
      _ = L ^ 3 * (L ^ 4 * (-Q)) := by rw [hfour]; ring
      _ = _ := by ring
  have hD : L ^ 7 ∣ α - A := ⟨-Q, hdiff⟩
  have hequiv (p : Fin 4 × Fin 4) : L ^ 7 ∣ α - g p ↔ L ^ 7 ∣ A - g p := by
    constructor
    · intro h
      convert dvd_sub h hD using 1
      ring
    · intro h
      convert dvd_add h hD using 1
      ring
  have h16 : (16 : GaussianInt) = ⟨16, 0⟩ := by decide
  have hcoord (z : GaussianInt) : (16 : GaussianInt) ∣ z ↔ Zsqrtd.re z % 16 = 0 ∧ Zsqrtd.im z % 16 = 0 := by
    constructor
    · rintro ⟨q, rfl⟩
      constructor <;> simp [h16]
    · rintro ⟨hre, him⟩
      refine ⟨⟨Zsqrtd.re z / 16, Zsqrtd.im z / 16⟩, ?_⟩
      ext <;> simp [h16] <;> omega
  have hpow : L * L ^ 7 = (16 : GaussianInt) := by
    dsimp only [L]
    decide
  have hL : L ≠ 0 := by
    dsimp only [L]
    decide
  have htest (z : GaussianInt) : L ^ 7 ∣ z ↔ Zsqrtd.re (L * z) % 16 = 0 ∧ Zsqrtd.im (L * z) % 16 = 0 := by
    rw [← hcoord]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, by rw [← hpow, mul_assoc]⟩
    · rintro ⟨q, hq⟩
      refine ⟨q, mul_left_cancel₀ hL ?_⟩
      calc
        L * z = 16 * q := hq
        _ = L * (L ^ 7 * q) := by rw [← hpow, mul_assoc]
  have table : ∀ a b : Fin 4, ∃! p : Fin 4 × Fin 4, L ^ 7 ∣ (1 + L ^ 3 * B a b) - g p := by
    unfold ExistsUnique
    simp only [htest, Prod.exists, Prod.forall]
    dsimp only [L, B, g]
    intro a b
    fin_cases a <;> fin_cases b <;> decide +kernel
  simp only [hequiv]
  exact table r s

end GaussianInt
