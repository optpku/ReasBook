/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_159_Fibres
public import NumberFields_Keune_2023.Ch9.Theorem_9_161_Units
public import Mathlib.NumberTheory.RamificationInertia.Unramified

@[expose] public noncomputable section
namespace NFHalf
open NFQuarter
open NumberField Polynomial
open scoped NumberField Pointwise
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
variable (m : ℤ) [Fact (Squarefree m)] [Fact (m ≠ 1)]

set_option maxHeartbeats 1200000 in
lemma coords_K (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1) :
    ∃ t : 𝓞 K, t^2 = t + (↑((m-1)/4:ℤ) : 𝓞 K) ∧ ∀ y : 𝓞 K, ∃ r s : ℤ, y = r + s*t := by
  obtain ⟨f,hf⟩ := equiv_sqrt m x hx
  have hi : IsIntegral ℤ (w m) := (coords m h _).mpr ⟨0,1,by simp⟩
  let t : 𝓞 K := ⟨f (w m),hi.map (f.restrictScalars ℤ)⟩
  refine ⟨t,?_,fun y => ?_⟩
  · apply (IsFractionRing.injective (𝓞 K) K)
    rw [map_pow,map_add,map_intCast]
    change f (w m)^2 = f (w m) + _
    rw [← map_pow,rel m h,map_add,map_intCast f ((m-1)/4:ℤ)]
  · have hy : IsIntegral ℤ (f.symm (y:K)) := y.isIntegral_coe.map (f.symm.restrictScalars ℤ)
    obtain ⟨r,s,e⟩ := (coords m h _).mp hy
    refine ⟨r,s,?_⟩
    apply (IsFractionRing.injective (𝓞 K) K)
    rw [map_add,map_mul,map_intCast,map_intCast]
    change (y:K) = r+s*f (w m)
    simpa using congrArg f e

def root (m : ℤ) (p : ℕ) := ∃ a : ZMod p, a^2 = a + ↑((m-1)/4:ℤ)

set_option maxHeartbeats 1200000 in
lemma residue_iff {p : ℕ} [hp : Fact p.Prime] (x : K) (hx : x ^ 2 = (m : K)) (h : m % 4 = 1)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Q.LiesOver (ratp p)] :
    Ideal.absNorm Q = p ↔ root m p := by
  classical
  obtain ⟨t,ht,gen⟩ := coords_K m x hx h
  let F := 𝓞 K ⧸ Q
  letI : Field F := Ideal.Quotient.field Q
  let π := Ideal.Quotient.mk Q
  have he : (p : F) = 0 := by
    have hv := (Ideal.mem_of_liesOver Q (ratp p) (p:ℤ)).mp (Ideal.subset_span (Set.mem_singleton _))
    simpa [F] using (Ideal.Quotient.eq_zero_iff_mem.mpr hv)
  let i : ZMod p →+* F := ZMod.castHom ((ringChar.spec F p).mp he) F
  have hi := i.injective
  have hh : π t ^ 2 = π t + ↑((m-1)/4:ℤ) := by rw [← map_pow,ht,map_add,map_intCast]
  have hc : Ideal.absNorm Q = Nat.card F := by
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  have hn := Ideal.ne_bot_of_liesOver_of_ne_bot (ratp_ne hp.out) Q
  haveI : Finite F := (Ideal.absNorm_ne_zero_iff Q).mp (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero hn))
  have e : Ideal.absNorm Q = p ↔ Function.Bijective i := by
    rw [Nat.bijective_iff_injective_and_card,and_iff_right hi,hc,Nat.card_eq_fintype_card (α := ZMod p),
      ZMod.card,eq_comm]
  rw [e]
  constructor
  · intro hbi
    obtain ⟨a,ha⟩ := hbi.2 (π t)
    refine ⟨a,hi ?_⟩
    rw [map_pow,map_add,map_intCast,ha,hh]
  · rintro ⟨a,ha⟩
    have hv : ∃ b, i b = π t := by
      have ee := congrArg i ha
      rw [map_pow,map_add,map_intCast] at ee
      have e : (i a - π t)*(1-i a-π t) = 0 := by linear_combination hh - ee
      rcases mul_eq_zero.mp e with h|h
      · exact ⟨a,sub_eq_zero.mp h⟩
      · exact ⟨1-a,by rw [map_sub,map_one]; exact sub_eq_zero.mp h⟩
    obtain ⟨b,hb⟩ := hv
    refine ⟨hi,fun z => ?_⟩
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r,s,rfl⟩ := gen y
    exact ⟨r+s*b,by rw [map_add,map_mul,hb,map_intCast,map_intCast,map_add,map_mul,
      map_intCast,map_intCast]⟩
end NFHalf
