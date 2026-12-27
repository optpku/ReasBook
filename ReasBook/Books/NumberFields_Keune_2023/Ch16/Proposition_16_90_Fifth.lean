/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Remark_16_63_Reduction

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open IsLocalRing NFArtin
local notation "v₀" => ValuativeRel.valuation
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (v₀ K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (v₀ K)
variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [IsAbelianGalois F E] [(v₀ F).HasExtension (v₀ E)]

set_option maxHeartbeats 1200000 in
/-- Over a residue field of order two the fifth cyclotomic layer is
unramified and arithmetic Frobenius squares a fifth root of unity. -/
lemma fifth_frobenius (hq : Nat.card κ[F] = 2) (hp : ((5 : ℕ) : κ[F]) ≠ 0)
    (z : E) (hz : z ^ 5 = 1) (hgen : IntermediateField.adjoin F ({z} : Set E) = ⊤) :
    ∃ φ : Gal(E/F), IsFrobenius F E φ ∧ φ z = z^2 := by
  have hz' : z^5 = algebraMap F E (((1 : 𝒪[F].unitGroup):Fˣ):F) := by simpa using hz
  obtain ⟨x,hx,hx0,_⟩ := residue_root (by decide : 0 < 5) 1 hz'
  have ha (σ : Gal(E/F)) : σ (x:E)^5 = 1 := by rw [← map_pow,hx,hz,map_one]
  have hu : IsUnramified F E := by
    rw [isUnramified_def,← reduce_ker]
    apply bot_unique
    intro σ hσ
    have h : reduceHom σ = 1 := MonoidHom.mem_ker.mp hσ
    have he := action_of_reduction hp σ x hx0 1 (by simp)
      (by rw [ha,hx,hz]) (by rw [h,map_one,Units.val_one,map_one,one_mul]; rfl)
    have he' : σ z = z := by simpa [hx] using he
    apply Subgroup.mem_bot.mpr
    apply AlgEquiv.coe_toAlgHom_injective
    have had : Algebra.adjoin F ({z} : Set E) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra,hgen]; rfl
    apply AlgHom.ext_of_adjoin_eq_top had
    intro y hy
    obtain rfl : y = z := hy
    exact he'
  obtain ⟨φ,hφ,_⟩ := IsFrobenius.existsUnique hu
  refine ⟨φ,hφ,?_⟩
  let y : 𝒪[E] := ⟨φ (x:E),preserves_integer φ x.property⟩
  have he : residue 𝒪[E] y = residue 𝒪[E] (x^2) := by
    rw [map_pow,← hq]
    have hr : reduceHom φ (residue 𝒪[E] x) = residue 𝒪[E] x ^ Nat.card κ[F] :=
      hφ.residueField_apply _
    exact hr
  have h5 : ((5:ℕ):κ[E]) ≠ 0 := by
    rw [← map_natCast (algebraMap κ[F] κ[E])]
    exact (map_ne_zero _).mpr hp
  have hpw : y^5 = (x^2)^5 := by
    apply Subtype.ext
    change φ (x:E) ^ 5 = ((x:E)^2)^5
    rw [ha, pow_right_comm,hx,hz,one_pow]
  have eq := unique_lift_pow _ h5 (by rw [map_pow]; exact pow_ne_zero _ hx0) hpw he
  rw [← hx]
  exact congrArg (fun z : 𝒪[E] => (z:E)) eq

end LocalField.NFTame
