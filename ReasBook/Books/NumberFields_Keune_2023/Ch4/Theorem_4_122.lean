/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_122_Matrix
public import NumberFields_Keune_2023.Ch4.Theorem_4_122_Product
public import NumberFields_Keune_2023.Ch4.Theorem_4_122_Mobius
public import Mathlib.Tactic
public import NumberFields_Keune_2023.Ch4.Corollary_4_123_FundamentalUnit
public import NumberFields_Keune_2023.Ch4.Example_4_116_Reduced
public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Squarefree.Basic

/-! # Theorem 4.69 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem orbitProduct_pow_eq_of_one_lt (m n : ℕ) (hm : 1 < m) (hsf : Squarefree m) (hn : 0 < n)
    {γ : ℝ} (hγ : γ ∈ Gamma m) (hperiod : (Real.gaussMap^[n]) γ = γ)
    (hminimal : ∀ k : ℕ, 0 < k → k < n → (Real.gaussMap^[k]) γ ≠ γ)
    {ν : ℝ} (hunit : IsOrderUnit m ν) (hν : 1 < ν) :
    ∃ l : ℕ, 0 < l ∧ ν = (∏ i : Fin n, (Real.gaussMap^[i]) γ) ^ l := by
  obtain ⟨t, rfl⟩ := hγ
  obtain ⟨X, Y, hv, hnrm⟩ := hunit
  have ha : 0 < 2*(t.a:ℝ) := by
    exact_mod_cast (show 0 < 2*t.a by linarith [t.a_pos])
  have hx : 1 < t.toReal := by
    apply (lt_div_iff₀ ha).mpr
    linarith [t.reduced_upper]
  have hy : -1 < t.conj := by
    apply (lt_div_iff₀ ha).mpr
    linarith [t.reduced_mid]
  have hy0 : t.conj < 0 :=
    div_neg_of_neg_of_pos (by linarith [t.reduced_lower]) ha
  obtain ⟨p,q,r,s,hd,hq,hs,hsq,hv',he,hey⟩ :=
    unit_mat (fieldDisc_pos hm) t.a_pos t.disc_eq hnrm t.toReal t.conj ν
      rfl rfl hv hx hy hy0 hν
  obtain ⟨k,hk,hret,hprod⟩ :=
    unit_cycle t.toReal t.conj ν hx hy hy0 p q r s hd hq hs hsq hv' he hey
  exact unit_period_pow hn hperiod hminimal hk hret ν hprod

end RealQuadratic
