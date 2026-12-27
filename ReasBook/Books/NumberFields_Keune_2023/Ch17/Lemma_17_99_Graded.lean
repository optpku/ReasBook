/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Units
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

set_option maxHeartbeats 1500000 in
/-- A quotient of the i-th principal units in which the next level and
all the specified residue increments vanish is a quotient of the
corresponding additive residue cokernel. -/
lemma graded_bound (i : ℕ) (hi : 0 < i) (w : O[K]) (hw : Ideal.span {w} = P[K] ^ i)
    (D : Subgroup Kˣ) (hs : U[K] ((i : ℤ) + 1) ≤ D)
    (R : AddSubgroup k[K]) (h : ∀ a : O[K], residue O[K] a ∈ R →
      ∀ x : Kˣ, x ∈ O[K].unitGroup → (x:K) = 1 + (w:K) * (a:K) → x ∈ D) :
    D.relIndex (U[K] i) ≤ Nat.card (k[K] ⧸ R) := by
  letI : Finite k[K] := inferInstanceAs (Finite (ResidueField (v₀ K).integer))
  let q := QuotientGroup.mk' D
  let V := (U[K] i).map q
  have hreps (z : V) : ∃ a : O[K], ∃ x ∈ U[K] i,
      (x:K) = 1 + (w:K) * (a:K) ∧ q x = z.val := by
    obtain ⟨x,hx,hz⟩ := z.property
    obtain ⟨_,b,hb,he⟩ := (mem_level _ x).mp hx
    rw [← hw,Ideal.mem_span_singleton] at hb
    obtain ⟨a,rfl⟩ := hb
    exact ⟨a,x,hx,he,hz⟩
  choose a x hx hex hq using hreps
  let c := (QuotientAddGroup.mk' R).comp (residue O[K]).toAddMonoidHom
  have inj : Function.Injective (fun z : V => c (a z)) := by
    intro u v huv
    have hd : residue O[K] (a u - a v) ∈ R := by
      rw [← QuotientAddGroup.ker_mk' R,AddMonoidHom.mem_ker,map_sub,map_sub]
      exact sub_eq_zero.mpr huv
    let d := w * (a u - a v)
    have hw' : w ∈ P[K]^i := by rw [← hw];exact Ideal.subset_span (Set.mem_singleton _)
    have hd' : d ∈ P[K]^i := Ideal.mul_mem_right _ _ hw'
    let y := liftUnit (1+d) (principal_isUnit hi hd')
    have hy : y ∈ O[K].unitGroup := lift_mem _ _
    have hey : (y:K) = 1 + (w:K) * ((a u:K) - (a v:K)) := rfl
    have hm : q y = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact h _ hd y hy hey
    have hx' (z : V) := ((mem_level _ _).mp (hx z)).1
    have he : (1+w*a u) - ((1+w*a v)*(1+d)) ∈ P[K]^(i+1) := by
      rw [show (1+w*a u) - ((1+w*a v)*(1+d)) = -(w*a v*d) by dsimp [d];ring]
      exact neg_mem (Ideal.pow_le_pow_right (show i+1 ≤ i+i by omega)
        (by rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hw') hd'))
    have hdiv := unit_difference (i+1) (x u) (x v*y) (hx' u)
      (O[K].unitGroup.mul_mem (hx' v) hy) (a:=1+w*a u) (b:=(1+w*a v)*(1+d))
      (hex u).symm (congrArg (· * (y:K)) (hex v).symm) he
    rw [Nat.cast_add,Nat.cast_one] at hdiv
    have hmem : x u / (x v*y) ∈ q.ker :=
      (show D = q.ker from (QuotientGroup.ker_mk' D).symm) ▸ hs hdiv
    rw [MonoidHom.mem_ker,map_div,map_mul,hm,mul_one,div_eq_one,hq,hq] at hmem
    exact Subtype.ext hmem
  rw [← QuotientGroup.ker_mk' D,Subgroup.relIndex_ker]
  exact Nat.card_le_card_of_injective _ inj

end NumberField.Ramification.NormSteps
