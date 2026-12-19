/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_1
import ReasLib.Analysis.Normed.VectorNorm
import ReasLib.Analysis.Normed.Lp.CoordinateNorm
import ReasLib.Analysis.Matrix.PosDef

open Matrix
open scoped BigOperators

-- Analogues checked for this item: `Seminorm`, `NormedSpace.Core`,
-- `PiLp.norm_seminormedAddCommGroupToPi`, `PiLp.norm_eq_of_nat`, `lp.norm_eq_ciSup`,
-- `Finset.sup'`, `Matrix.PosDef`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_1.lean
A vector norm on real coordinate vectors satisfies the following four laws.
-/
#check (@_root_.isVectorNorm_iff : ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
  IsVectorNorm f ↔
    (∀ x, 0 ≤ f x) ∧
      (∀ x, f x = 0 ↔ x = 0) ∧
      (∀ (a : ℝ) (x : Fin n → ℝ), f (a • x) = |a| * f x) ∧
      ∀ x y : Fin n → ℝ, f (x + y) ≤ f x + f y)

#check (@_root_.IsVectorNorm : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → Prop)

section
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ}

#check (_root_.IsVectorNorm.map_zero : IsVectorNorm f → f 0 = 0)
#check (_root_.IsVectorNorm.map_neg : IsVectorNorm f → ∀ x, f (-x) = f x)
#check (_root_.IsVectorNorm.toSeminorm : IsVectorNorm f → Seminorm ℝ (Fin n → ℝ))
#check (_root_.IsVectorNorm.toSeminorm_apply :
  ∀ (hf : IsVectorNorm f) (x : Fin n → ℝ), hf.toSeminorm x = f x)
#check (_root_.IsVectorNorm.toSeminorm_eq_zero_iff :
  ∀ (hf : IsVectorNorm f) (x : Fin n → ℝ), hf.toSeminorm x = 0 ↔ x = 0)
#check (_root_.IsVectorNorm.toAddGroupNorm : IsVectorNorm f → AddGroupNorm (Fin n → ℝ))
#check (_root_.IsVectorNorm.toAddGroupNorm_apply :
  ∀ (hf : IsVectorNorm f) (x : Fin n → ℝ), hf.toAddGroupNorm x = f x)

#check (@_root_.lpNorm n : ∀ (p : ENNReal) [Fact (1 ≤ p)], (Fin n → ℝ) → ℝ)
#check (@_root_.lpNorm_eq_sum n : ∀ (p : ENNReal) [Fact (1 ≤ p)], 0 < p.toReal →
  ∀ x : Fin n → ℝ, lpNorm p x = (∑ i : Fin n, |x i| ^ p.toReal) ^ (1 / p.toReal))
#check (@_root_.lpNorm_isVectorNorm n : ∀ (p : ENNReal) [Fact (1 ≤ p)],
  IsVectorNorm (fun x : Fin n → ℝ ↦ lpNorm p x))
#check (_root_.linftyNorm : (Fin n → ℝ) → ℝ)
#check (_root_.l1Norm : (Fin n → ℝ) → ℝ)
#check (_root_.l2Norm : (Fin n → ℝ) → ℝ)
#check (@_root_.linftyNorm_eq_finset_sup'_abs n : ∀ [Nonempty (Fin n)] (x : Fin n → ℝ),
  ‖x‖∞ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|))
#check (_root_.linftyNorm_eq_iSup_abs : ∀ x : Fin n → ℝ, ‖x‖∞ = ⨆ i : Fin n, |x i|)
#check (_root_.linftyNorm_isVectorNorm : IsVectorNorm (fun x : Fin n → ℝ ↦ ‖x‖∞))
#check (_root_.l1Norm_eq_sum_abs : ∀ x : Fin n → ℝ, ‖x‖₁ = ∑ i : Fin n, |x i|)
#check (_root_.l1Norm_isVectorNorm : IsVectorNorm (fun x : Fin n → ℝ ↦ ‖x‖₁))
#check (_root_.l2Norm_eq_sqrt_sum_sq :
  ∀ x : Fin n → ℝ, ‖x‖₂ = Real.sqrt (∑ i : Fin n, |x i| ^ (2 : ℕ)))
#check (_root_.l2Norm_isVectorNorm : IsVectorNorm (fun x : Fin n → ℝ ↦ ‖x‖₂))

#check (_root_.ellipsoidNorm : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → ℝ)
#check (_root_.ellipsoidNorm_eq_sqrt_dotProduct_mulVec :
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    ellipsoidNorm A x = Real.sqrt (x ⬝ᵥ (A *ᵥ x)))
#check (_root_.ellipsoidNorm_isVectorNorm :
  ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef → IsVectorNorm (ellipsoidNorm A))

end
