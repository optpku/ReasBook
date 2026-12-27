/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_DVR

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]

def lift (σ : Gal(E/F)) : O[E].decompositionSubgroup F :=
  ⟨σ, by rw [decompositionSubgroup_local_integer_eq_top F E]; trivial⟩

/-- Action of the full local Galois group on the valuation ring. -/
def act : Gal(E/F) →* (O[E] ≃+* O[E]) where
  toFun σ := MulSemiringAction.toRingAut (O[E].decompositionSubgroup F) O[E] (lift F E σ)
  map_one' := by ext x; rfl
  map_mul' := by intro x y; ext z; rfl

lemma act_coe (σ : Gal(E/F)) (x : O[E]) :
    (act F E σ x : E) = σ (x:E) := rfl

lemma fixes_base (σ : Gal(E/F)) (x : O[F]) :
    act F E σ (algebraMap O[F] O[E] x) = algebraMap O[F] O[E] x :=
  Subtype.ext (σ.commutes (x:F))

lemma mem_iff (σ : Gal(E/F)) (i : ℤ) : σ ∈ ramificationFiltration F E i ↔
    ∀ x : O[E], act F E σ x - x ∈ P[E] ^ (i+1).toNat := by
  constructor
  · rintro ⟨g,hg,he⟩ x
    have he' : g = lift F E σ := Subtype.ext he
    subst g
    exact hg x
  · exact fun h => ⟨lift F E σ,h,rfl⟩

lemma start : ramificationFiltration F E (-1) = ⊤ := by
  apply top_unique
  intro σ _
  rw [mem_iff]
  intro x
  simp

set_option maxHeartbeats 1500000 in
lemma normal (i : ℤ) : (ramificationFiltration F E i).Normal := by
  constructor
  intro σ h g
  rw [mem_iff] at h ⊢
  intro x
  let f := act F E g
  have he : act F E (g*σ*g⁻¹) x - x =
      f (act F E σ (act F E g⁻¹ x) - act F E g⁻¹ x) := by
    rw [map_sub]
    change act F E _ x - x = act F E g (act F E σ (act F E g⁻¹ x)) -
      act F E g (act F E g⁻¹ x)
    have hx : act F E g (act F E g⁻¹ x) = x := by
      change (act F E g * act F E g⁻¹) x = x
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [hx,map_mul,map_mul]
    rfl
  rw [he]
  have hle : (P[E] ^ (i+1).toNat).map f.toRingHom ≤ P[E] ^ (i+1).toNat := by
    rw [Ideal.map_pow]
    apply Ideal.pow_right_mono
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    change f y ∈ P[E]
    rw [mem_maximalIdeal,mem_nonunits_iff] at hy ⊢
    exact fun h' => hy (by simpa using h'.map f.symm)
  exact hle (Ideal.mem_map_of_mem f.toRingHom (h _))

set_option maxHeartbeats 1500000 in
lemma generator_injective (γ : O[E]) (hγ : Algebra.adjoin O[F] {γ} = ⊤) :
    Function.Injective (fun σ : Gal(E/F) => act F E σ γ) := by
  intro σ τ h
  have he : act F E (τ⁻¹ * σ) γ = γ := by
    change act F E σ γ = act F E τ γ at h
    rw [map_mul]
    change act F E τ⁻¹ (act F E σ γ) = γ
    rw [h]
    change (act F E τ⁻¹ * act F E τ) γ = γ
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  letI := field_dvr E
  symm
  apply inv_mul_eq_one.mp
  apply eq_one_of_mem_all_ramificationFiltration
  intro i
  apply (mem_ramificationFiltration_iff_generator (lift F E (τ⁻¹ * σ)) _ γ hγ).mpr
  change act F E (τ⁻¹ * σ) γ - γ ∈ _
  rw [he,sub_self]
  exact Ideal.zero_mem _

end NumberField.Ramification.Restriction
