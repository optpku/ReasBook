/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.FieldTheory.Galois.Abelian
public import NumberFields_Keune_2023.Ch17.Lemma_17_107
public import NumberFields_Keune_2023.Ch16.Theorem_16_25_Coordinates
public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Principal

/-! # Lemma 17.45 · Keune, *Number Fields* -/

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing Module
namespace NumberField.Ramification.NormChain
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "V[" A "," B "]" => ramificationFiltration A B
open _root_.LocalField
variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsAbelianGalois F E]

section
variable [CharZero F]

lemma norm_index : (Algebra.normGroup F E).index = finrank F E := by
  rw [← NFArithmetic.arithmetic_ker F E, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (NFArithmetic.arithmetic_surjective F E),
    Subgroup.card_top, IsGalois.card_aut_eq_finrank]

set_option maxHeartbeats 280000 in
lemma deep : ∃ t : ℤ, U[F] t ≤ Algebra.normGroup F E := by
  let n := finrank F E
  have hn : (n:O[F]) ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos.ne')
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O[F]
  have hπ' : π ∈ P[F] := mem_nonunits_iff.mpr hπ.not_isUnit
  have hd : Ideal.span {(n:O[F])*π*n} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (mul_ne_zero hn hπ.ne_zero) hn)
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hd hπ
  rw [← Ideal.span_singleton_pow,← hπ.maximalIdeal_eq] at ht
  letI := IsTopologicalAddGroup.rightUniformSpace F
  letI := isUniformAddGroup_of_addCommGroup (G := F)
  letI : IsAdicComplete P[F] O[F] :=
    inferInstanceAs (IsAdicComplete (maximalIdeal (v₀ F).integer) (v₀ F).integer)
  refine ⟨(t:ℤ),?_⟩
  intro x hx
  obtain ⟨hu,a,ha,hx'⟩ := (NormSteps.mem_level t x).mp hx
  let y := O[F].unitGroupMulEquiv ⟨x,hu⟩
  have he : (y:O[F])-1 = a := by
    apply Subtype.ext
    change (x:F) - 1 = (a:F)
    rw [hx',add_sub_cancel_left]
  have hy : y ∈ NFPower.U ((n:O[F])*π*n) := by
    rw [NFPower.mem_U,he,← Ideal.mem_span_singleton,ht]
    exact ha
  rw [← NFPower.power_image n hπ'] at hy
  obtain ⟨z,_,hz⟩ := hy
  have hz' : (O[F].unitGroupMulEquiv.symm z).val ^ n = x := by
    change z ^ n = y at hz
    have hz₁ := congrArg O[F].unitGroupMulEquiv.symm hz
    unfold y at hz₁
    rw [map_pow,MulEquiv.symm_apply_apply] at hz₁
    exact congrArg Subtype.val hz₁
  rw [← hz']
  exact NFUnitNorm.norm_pow _

end

/-- The filtration in the norm quotient. -/
def layer (i : ℤ) : Subgroup Fˣ := U[F] i ⊔ Algebra.normGroup F E

lemma layer_anti : Antitone (layer F E) :=
  fun _ _ hk => sup_le_sup_right (unitFiltration_antitone _ hk) _

lemma layer_pos_of_index (hidx : (Algebra.normGroup F E).index = finrank F E) (i : ℤ) : 0 < (layer F E i).index := by
  refine Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ?_ (Subgroup.index_dvd_of_le
    (show Algebra.normGroup F E ≤ layer F E i from le_sup_right)))
  rw [hidx]
  exact finrank_pos.ne'

lemma layer_pos [CharZero F] (i : ℤ) : 0 < (layer F E i).index :=
  layer_pos_of_index F E (norm_index F E) i

variable (ψ : ℤ → ℤ) (hψ : ∀ i : ℤ, -1 ≤ i → herbrandPhi F E (ψ i) = (i : ℝ))

include hψ in
lemma inverse_step (i : ℤ) (hi : -1 ≤ i) :
    ψ i + 1 ≤ ψ (i+1) := by
  apply Int.lt_iff_add_one_le.mp
  suffices (ψ i : ℝ) < (ψ (i+1) : ℝ) by exact_mod_cast this
  apply (herbrandPhi_strictMono F E).lt_iff_lt.mp
  rw [hψ i hi, hψ (i+1) (by omega)]
  exact_mod_cast (show i < i+1 by omega)

set_option maxHeartbeats 280000 in
include hψ in
lemma sandwich (i : ℤ) (hi : -1 ≤ i) :
    let a := (layer F E (i+1)).relIndex (layer F E i)
    let b := (U[F] (i+1) ⊔ N[F,E] (ψ i)).relIndex (U[F] i)
    a ≤ b ∧ b * Nat.card (V[F,E] (ψ i+1)) ≤ Nat.card (V[F,E] (ψ i)) ∧
    Nat.card (V[F,E] (ψ (i+1))) ≤ Nat.card (V[F,E] (ψ i+1)) := by
  have h := norm_estimate_at_inverse i (ψ i) hi (hψ i hi)
  refine ⟨?_,?_,?_⟩
  · have hu : U[F] (i+1) ≤ U[F] i := unitFiltration_antitone _ (by omega)
    have hs : layer F E i = layer F E (i+1) ⊔ U[F] i := by
      unfold layer
      rw [sup_comm (U[F] (i+1)),sup_assoc,sup_of_le_right hu,sup_comm]
    have hn : N[F,E] (ψ i) ≤ Algebra.normGroup F E := by
      rintro _ ⟨u,_,rfl⟩
      exact ⟨u,rfl⟩
    rw [hs,Subgroup.relIndex_sup_left]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NormTower.finite_norm_index F E i _ hi h))
      (Subgroup.relIndex_dvd_of_le_left _ (sup_le_sup_left hn _))
  · have hp : 0 < Nat.card (V[F,E] (ψ i+1)) := Nat.card_pos
    have hc := (le_div_iff₀ (Nat.cast_pos.mpr hp : (0:ℝ) < Nat.card (V[F,E] (ψ i+1)))).mp h.2.2.2.2
    exact_mod_cast hc
  · have hV := ramificationFiltration_antitone F E (inverse_step F E ψ hψ i hi)
    exact Nat.card_le_card_of_injective (Subgroup.inclusion hV) (Subgroup.inclusion_injective hV)

/- Telescoping in the finite norm quotient, avoiding real products and division. -/
set_option maxHeartbeats 280000 in
include hψ in
lemma decreasing (i j : ℤ) (hi : -1 ≤ i) (hij : i ≤ j) :
    (layer F E j).index * Nat.card (V[F,E] (ψ j)) ≤
    (layer F E i).index * Nat.card (V[F,E] (ψ i)) := by
  induction j, hij using Int.leInduction with
  | base => exact le_rfl
  | succ k hk ih =>
    obtain ⟨ha,hb,hc⟩ := sandwich F E ψ hψ k (hi.trans hk)
    apply le_trans _ ih
    rw [← Subgroup.relIndex_mul_index (layer_anti F E (show k ≤ k+1 by omega)),
      mul_comm _ (layer F E k).index, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul ha hc).trans hb)

set_option maxHeartbeats 280000 in
include hψ in
lemma exact_size_of_index (hidx : (Algebra.normGroup F E).index = finrank F E)
    (hdeep : ∃ t : ℤ, U[F] t ≤ Algebra.normGroup F E) (i : ℤ) (hi : -1 ≤ i) :
    (layer F E i).index * Nat.card (V[F,E] (ψ i)) = finrank F E := by
  obtain ⟨t,ht⟩ := hdeep
  have h₀ : ψ (-1) = -1 := by
    apply herbrandPhi_int_injective (F:=F) (E:=E)
    rw [hψ _ le_rfl]
    simp only [Int.cast_neg,Int.cast_one,herbrandPhi_neg_one]
  have up := decreasing F E ψ hψ (-1) i le_rfl hi
  have down := decreasing F E ψ hψ i (max i t) hi (le_max_left _ _)
  rw [h₀,Restriction.start,Subgroup.card_top,IsGalois.card_aut_eq_finrank,
    show layer F E (-1) = ⊤ by rw [layer,unitFiltration_neg_one,sup_of_le_left le_top],
    Subgroup.index_top,one_mul] at up
  have he : layer F E (max i t) = Algebra.normGroup F E :=
    sup_of_le_right ((unitFiltration_antitone _ (le_max_right i t)).trans ht)
  rw [he,hidx] at down
  exact le_antisymm up ((Nat.le_mul_of_pos_right _ Nat.card_pos).trans down)

variable [CharZero F]

include hψ in
lemma exact_size (i : ℤ) (hi : -1 ≤ i) :
    (layer F E i).index * Nat.card (V[F,E] (ψ i)) = finrank F E :=
  exact_size_of_index F E ψ hψ (norm_index F E) (deep F E) i hi

set_option maxHeartbeats 280000 in
include hψ in
lemma equality (i : ℤ) (hi : -1 ≤ i) :
    let a := (layer F E (i+1)).relIndex (layer F E i)
    let b := (U[F] (i+1) ⊔ N[F,E] (ψ i)).relIndex (U[F] i)
    a = b ∧ (b:ℝ) = psiRatio (V[F,E]) ψ i := by
  obtain ⟨ha,hb,hc⟩ := sandwich F E ψ hψ i hi
  let a := (layer F E (i+1)).relIndex (layer F E i)
  let b := (U[F] (i+1) ⊔ N[F,E] (ψ i)).relIndex (U[F] i)
  have he : a * Nat.card (V[F,E] (ψ (i+1))) = Nat.card (V[F,E] (ψ i)) := by
    apply Nat.eq_of_mul_eq_mul_left (layer_pos F E i)
    rw [← mul_assoc,mul_comm _ a,Subgroup.relIndex_mul_index (layer_anti F E (by omega)),
      exact_size F E ψ hψ (i+1) (by omega),exact_size F E ψ hψ i hi]
  have hx : b * Nat.card (V[F,E] (ψ i+1)) = Nat.card (V[F,E] (ψ i)) :=
    le_antisymm hb (he.symm.le.trans (Nat.mul_le_mul ha hc))
  refine ⟨le_antisymm ha ?_,?_⟩
  · exact Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left b hc).trans (hx.trans he.symm).le) Nat.card_pos
  · have hp : 0 < Nat.card (V[F,E] (ψ i+1)) := Nat.card_pos
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr
    exact_mod_cast hx

end NumberField.Ramification.NormChain

end

@[expose] public section

namespace NumberFieldText.Ch17

universe u

open NumberField.Ramification

set_option maxHeartbeats 280000 in
theorem abelian_local_norm_unit_index_eq_herbrand_ratio
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    -- §17.3 opens with characteristic-zero local fields (p. 457).
    [CharZero F] (ψ : ℤ → ℤ) (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ))

    (i : ℤ) (hi : -1 ≤ i) :
    let U := unitFiltration (ValuativeRel.valuation F).valuationSubring
    let N := Algebra.normGroup F E
    let NU := normUnitFiltration F E (ValuativeRel.valuation E).valuationSubring
    let a := (U (i + 1) ⊔ N).relIndex (U i ⊔ N)
    let b := (U (i + 1) ⊔ NU (ψ i)).relIndex (U i)
    a = b ∧ (b : ℝ) = psiRatio (ramificationFiltration F E) ψ i :=
  NormChain.equality F E ψ hψ i hi

end NumberFieldText.Ch17
