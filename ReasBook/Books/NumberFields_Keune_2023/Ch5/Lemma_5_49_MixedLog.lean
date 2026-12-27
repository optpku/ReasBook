/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

noncomputable section

noncomputable def mixedLog (r s : ℕ) (x : (Fin r → ℝˣ) × (Fin s → ℂˣ)) : Fin (r + s) → ℝ :=
  Fin.append (fun i ↦ Real.log |(x.1 i : ℝ)|) (fun j ↦ Real.log (Complex.normSq (x.2 j : ℂ)))

theorem mixedLog_apply_castAdd (r s : ℕ) (x : (Fin r → ℝˣ) × (Fin s → ℂˣ)) (i : Fin r) :
    mixedLog r s x (Fin.castAdd s i) = Real.log |(x.1 i : ℝ)| :=
  Fin.append_left _ _ _

theorem mixedLog_apply_natAdd (r s : ℕ) (x : (Fin r → ℝˣ) × (Fin s → ℂˣ)) (j : Fin s) :
    mixedLog r s x (Fin.natAdd r j) = Real.log (Complex.normSq (x.2 j : ℂ)) :=
  Fin.append_right _ _ _

theorem mixedLog_complex_eq_two_mul_log (z : ℂˣ) :
    Real.log (Complex.normSq (z : ℂ)) = 2 * Real.log ‖(z : ℂ)‖ := by
  rw [Complex.normSq_eq_norm_sq, Real.log_pow]
  norm_num

noncomputable def mixedLogHom (r s : ℕ) :
    Additive ((Fin r → ℝˣ) × (Fin s → ℂˣ)) →+ (Fin (r + s) → ℝ) where
  toFun y := mixedLog r s y.toMul
  map_zero' := by
    apply funext
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simp [mixedLog]
    · simp [mixedLog]
  map_add' := by
    intro x y
    apply funext
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · change mixedLog r s (x.toMul * y.toMul) _ = mixedLog r s x.toMul _ + mixedLog r s y.toMul _
      simp only [mixedLog_apply_castAdd, Prod.fst_mul, Pi.mul_apply, Units.val_mul, abs_mul]
      exact Real.log_mul (abs_ne_zero.mpr (x.toMul.1 i).ne_zero)
        (abs_ne_zero.mpr (y.toMul.1 i).ne_zero)
    · change mixedLog r s (x.toMul * y.toMul) _ = mixedLog r s x.toMul _ + mixedLog r s y.toMul _
      simp only [mixedLog_apply_natAdd, Prod.snd_mul, Pi.mul_apply, Units.val_mul, map_mul]
      exact Real.log_mul (Complex.normSq_eq_zero.not.mpr (x.toMul.2 j).ne_zero)
        (Complex.normSq_eq_zero.not.mpr (y.toMul.2 j).ne_zero)

/-- The unbundling equation for `mixedLogHom`: on `Additive.ofMul x` the homomorphism `mixedLogHom`
agrees with the plain function `mixedLog r s`. -/
theorem mixedLogHom_apply (r s : ℕ) (x : (Fin r → ℝˣ) × (Fin s → ℂˣ)) :
    mixedLogHom r s (Additive.ofMul x) = mixedLog r s x := rfl

end
