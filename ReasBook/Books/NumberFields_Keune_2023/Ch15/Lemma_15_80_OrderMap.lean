/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_78
public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Product

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFUnram
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFIndex NFSplit MulAction Multiplicative
variable [FiniteDimensional K L]

def ord (p : HeightOneSpectrum (𝓞 K)) : (p.adicCompletion K)ˣ →* Multiplicative ℤ where
  toFun a := ofAdd (p.adicValuation K a.val)
  map_one' := by simp [HeightOneSpectrum.adicValuation]
  map_mul' a b := congrArg ofAdd (p.adicValuation_mul K a b)

set_option maxHeartbeats 1800000 in
lemma surj_ord (p : HeightOneSpectrum (𝓞 K)) : Function.Surjective (ord p) := by
  intro z
  obtain ⟨a,ha⟩ := p.valuation_surjective K (WithZero.exp (-z.toAdd))
  have h0 : a ≠ 0 := by
    intro h
    rw [h,map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  refine ⟨Units.map (algebraMap K (p.adicCompletion K)).toMonoidHom (Units.mk0 a h0),?_⟩
  change ofAdd (p.adicValuation K (a : p.adicCompletion K)) = z
  rw [HeightOneSpectrum.adicValuation,p.valuedAdicCompletion_eq_valuation',ha,WithZero.log_exp,neg_neg]
  rfl

lemma ker_ord (p : HeightOneSpectrum (𝓞 K)) : (ord p).ker = (p.adicCompletionIntegers K).units := by
  ext a
  exact p.adicValuation_eq_zero_iff K a

set_option maxHeartbeats 1800000 in
lemma close_ord (p : HeightOneSpectrum (𝓞 K)) (x y : (p.adicCompletion K)ˣ)
    (hy : y.val ∈ closeSet p 1 x) : ord p y = ord p x := by
  apply div_eq_one.mp
  rw [← map_div]
  change y / x ∈ (ord p).ker
  rw [ker_ord,HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one,Units.val_div_eq_div_val]
  let v : Valuation (p.adicCompletion K) ℤᵐ⁰ := Valued.v
  have h1 : v (y.val / x.val - 1) < v 1 := by
    rw [map_one]
    exact lt_of_le_of_lt hy.2 (show WithZero.exp (-1 : ℤ) < WithZero.exp 0 by
      rw [WithZero.exp_lt_exp];norm_num)
  exact (v.map_eq_of_sub_lt h1).trans (map_one v)

end NumberField.NFUnram
