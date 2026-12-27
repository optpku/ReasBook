/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Theorem_12_59_Sign
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

noncomputable section

open scoped NumberField

universe u v w

namespace NumberField.Units

variable (L : Type v) [Field L] (G : Type v) [Group G] [MulSemiringAction G L]
  [NumberField L]

@[implicit_reducible]
noncomputable def ringOfIntegersUnitsMulDistribMulAction : MulDistribMulAction G (𝓞 L)ˣ :=
  _root_.Units.mulDistribMulActionRight

/-- The action `ringOfIntegersUnitsMulDistribMulAction` on `(𝓞 L)ˣ` is the action of `G` on `L` on
underlying elements: the underlying element of `g • u` is `g • ↑u`. -/
@[simp] theorem coe_ringOfIntegersUnits_smul (g : G) (u : (𝓞 L)ˣ) :
    (((ringOfIntegersUnitsMulDistribMulAction L G).smul g u : (𝓞 L)ˣ) : 𝓞 L) =
      g • (u : 𝓞 L) := rfl

end NumberField.Units

namespace NFGlobal
set_option backward.isDefEq.respectTransparency false

open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField
variable (K : Type) (L : Type v) [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
variable {G : Type v} [CommGroup G] [Fintype G]

def logarithm (w : InfinitePlace L) : Additive (𝓞 L)ˣ →+ ℝ where
  toFun x := w.mult * Real.log (w (x.toMul : L))
  map_zero' := by simp
  map_add' := by intro a b;simp [Real.log_mul,mul_add]

set_option maxHeartbeats 1200000 in
lemma unit_family [MulDistribMulAction G (𝓞 L)ˣ] (e : G ≃* Gal(L/K))
    (he : ∀ (g : G) (u : (𝓞 L)ˣ), ((g • u : (𝓞 L)ˣ) : L) = e g (u : L)) :
    ∃ a : InfinitePlace L → Additive (𝓞 L)ˣ,
      (∀ (g : G) w, a (e g • w) = Additive.ofMul (g • (a w).toMul)) ∧
      Function.Injective (lattice a) ∧ (lattice a).range.index ≠ 0 := by
  classical
  choose u hu using dirichletUnitTheorem.exists_unit L
  let a (w : InfinitePlace L) : Additive (𝓞 L)ˣ :=
    Additive.ofMul (∏ g : G,g • u ((e g)⁻¹ • w))
  have h (x y : InfinitePlace L) (hne : x ≠ y) : logarithm L x (a y) < 0 := by
    have ht : a y = ∑ g : G,Additive.ofMul (g • u ((e g)⁻¹ • y)) := ofMul_prod ..
    rw [ht,map_sum]
    apply Finset.sum_neg _ Finset.univ_nonempty
    intro g _
    change (x.mult:ℝ) * Real.log (x ((g • u ((e g)⁻¹ • y) : (𝓞 L)ˣ) : L)) < 0
    rw [he]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast mult_pos (w := x))
      (hu _ _ (fun h => hne (MulAction.injective ((e g)⁻¹) h)))
  have hi := lattice_inj a (logarithm L) h (fun y => sum_mult_mul_log (a y).toMul)
  refine ⟨a,?_,hi,lattice_index _ hi ?_⟩
  · intro g w
    unfold a
    apply Additive.ofMul.injective.eq_iff.mpr
    change (∏ i : G,i • u ((e i)⁻¹ • e g • w)) = g • (∏ i : G,i • u ((e i)⁻¹ • w))
    rw [Finset.smul_prod',← Equiv.prod_comp (Equiv.mulLeft g)]
    apply Finset.prod_congr rfl
    intro i _
    change (g*i) • u ((e (g*i))⁻¹ • e g • w) = _
    rw [map_mul,mul_inv_rev,mul_smul,mul_smul,inv_smul_smul]
  · let f := LinearMap.fst ℤ (Additive (𝓞 L)ˣ) ℤ
    have ht := (LinearMap.ker f).finrank_quotient_add_finrank
    rw [(f.quotKerEquivOfSurjective (fun x => ⟨(x,0),rfl⟩)).finrank_eq] at ht
    unfold f at ht
    rw [LinearMap.ker_fst,LinearMap.finrank_range_of_inj (f := LinearMap.inr ℤ (Additive (𝓞 L)ˣ) ℤ) (fun _ _ h => congrArg Prod.snd h),
      NumberField.Units.finrank_eq,NumberField.Units.rank,Module.finrank_self] at ht
    rw [← ht]
    have := Fintype.card_pos (α := InfinitePlace L)
    omega

end NFGlobal
