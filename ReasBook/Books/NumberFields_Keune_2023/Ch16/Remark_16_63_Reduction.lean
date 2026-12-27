/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Residue
public import Mathlib.Algebra.Ring.GeomSum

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

/-- Two roots of the same nonzero residue with the same residue class
coincide when the residue characteristic does not divide the exponent. -/
lemma unique_lift_pow {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (f : R →+* k) (hn : (n : k) ≠ 0) {x y : R} (hy : f y ≠ 0)
    (he : x ^ n = y ^ n) (hr : f x = f y) : x = y := by
  have h := geom_sum₂_mul x y n
  rw [he, sub_self] at h
  rcases mul_eq_zero.mp h with hs | hxy
  · have h0 := congrArg f hs
    simp only [map_sum,map_mul,map_pow,hr,map_zero,geom_sum₂_self] at h0
    exact False.elim ((mul_ne_zero hn (pow_ne_zero _ hy)) h0)
  · exact sub_eq_zero.mp hxy

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [FiniteDimensional F E] [(v₀ F).HasExtension (v₀ E)]

lemma action_of_reduction (hn : (n : κ[F]) ≠ 0) (σ : Gal(E/F)) (x : 𝒪[E])
    (hx : residue 𝒪[E] x ≠ 0) (c : 𝒪[F].unitGroup)
    (hc : ((c : Fˣ) : F) ^ n = 1) (hσ : (σ (x : E)) ^ n = (x : E) ^ n)
    (hr : reduceHom σ (residue 𝒪[E] x) =
      algebraMap κ[F] κ[E] (𝒪[F].unitGroupToResidueFieldUnits c : κ[F]) * residue 𝒪[E] x) :
    σ (x:E) = algebraMap F E ((c:Fˣ):F) * (x:E) := by
  let y : 𝒪[E] := ⟨σ (x:E),preserves_integer σ x.property⟩
  let z := algebraMap 𝒪[F] 𝒪[E] (𝒪[F].unitGroupMulEquiv c : 𝒪[F]) * x
  have hz : residue 𝒪[E] z ≠ 0 := by
    unfold z
    rw [map_mul]
    exact mul_ne_zero ((map_ne_zero (algebraMap κ[F] κ[E])).mpr
      (𝒪[F].unitGroupToResidueFieldUnits c).ne_zero) hx
  have hn' : (n:κ[E]) ≠ 0 := by
    rw [← map_natCast (algebraMap κ[F] κ[E])]
    exact (map_ne_zero _).mpr hn
  have hp : y^n = z^n := by
    apply Subtype.ext
    change (σ (x:E))^n = (algebraMap F E ((c:Fˣ):F) * (x:E))^n
    rw [hσ,mul_pow,← map_pow,hc,map_one,one_mul]
  have he : residue 𝒪[E] y = residue 𝒪[E] z := by
    unfold z
    rw [map_mul]
    exact hr
  exact congrArg (fun a : 𝒪[E] => (a:E)) (unique_lift_pow _ hn' hz hp he)

end LocalField.NFTame
