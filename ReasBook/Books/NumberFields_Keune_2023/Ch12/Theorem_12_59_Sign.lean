/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
universe u v w
namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
open AddSubgroup

variable {U : Type v} [AddCommGroup U]

def lattice (a : X → U) : (X → ℤ) →+ U × ℤ where
  toFun c := (∑ i,c i • a i,∑ i,c i)
  map_zero' := by simp
  map_add' := by intros;simp [add_smul,Finset.sum_add_distrib]

set_option maxHeartbeats 1200000 in
lemma lattice_inj (a : X → U) (L : X → U →+ ℝ)
    (h : ∀ x y : X,x ≠ y → L x (a y) < 0)
    (hs : ∀ y, ∑ x,L x (a y) = 0) : Function.Injective (lattice a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have hc₁ : (∑ i,c i • a i) = 0 := congrArg Prod.fst hc
  have hc₂ : (∑ i,c i) = 0 := congrArg Prod.snd hc
  by_contra he
  obtain ⟨i,hi⟩ : ∃ i, 0 < c i := by
    by_contra! h
    exact he (funext fun i => (Finset.sum_eq_zero_iff_of_nonpos
      (fun j _ => h j)).mp hc₂ i (Finset.mem_univ _))
  obtain ⟨j,hj⟩ : ∃ j, c j < 0 := by
    by_contra! h
    exact he (funext fun i => (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => h j)).mp hc₂ i (Finset.mem_univ _))
  let T := Finset.univ.filter fun x => 0 < c x
  let f : U →+ ℝ := ∑ x ∈ T,L x
  have hf (y : X) : f (a y) = ∑ x ∈ T,L x (a y) := AddMonoidHom.finsetSum_apply _ _ _
  have hp (y : X) (hy : 0 < c y) : 0 < f (a y) := by
    have ht : ∑ x ∈ Tᶜ,L x (a y) < 0 := by
      refine Finset.sum_neg' (fun x hx => (h x y (fun e => ?_)).le)
        ⟨j,by simp [T,hj.le],h j y (by intro e;subst j;omega)⟩
      subst x;exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)
    rw [hf]
    linarith [Finset.sum_add_sum_compl T (fun x => L x (a y)),hs y]
  have hh : 0 < ∑ y,c y • f (a y) := by
    refine Finset.sum_pos' (fun y _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · rw [zsmul_eq_mul]
      by_cases h₀ : 0 < c y
      · exact (mul_pos (by exact_mod_cast h₀) (hp y h₀)).le
      · refine mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast not_lt.mp h₀) ?_
        rw [hf]
        exact Finset.sum_nonpos (fun x hx => (h x y (by rintro rfl;simpa [T,h₀] using hx)).le)
    · rw [zsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hi) (hp i hi)
  rw [← show f (∑ i,c i • a i) = ∑ y,c y • f (a y) by simp only [map_sum,map_zsmul],
    hc₁,map_zero] at hh
  exact lt_irrefl _ hh

set_option maxHeartbeats 1200000 in
lemma lattice_index [Module.Finite ℤ U] (i : (X → ℤ) →+ U) (hi : Function.Injective i)
    (hr : Module.finrank ℤ U = Fintype.card X) : i.range.index ≠ 0 := by
  let f := i.toIntLinearMap
  have he := (LinearMap.range f).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (f := f) hi,Module.finrank_pi,hr] at he
  have ht : Module.finrank ℤ (U ⧸ LinearMap.range f) = 0 := by omega
  haveI := Module.finite_of_fg_torsion (U ⧸ LinearMap.range f)
    (Module.finrank_eq_zero_iff_isTorsion.mp ht)
  exact (Nat.card_pos (α := U ⧸ LinearMap.range f)).ne'

end NFGlobal
