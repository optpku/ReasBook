/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_39
public import NumberFields_Keune_2023.Ch16.Theorem_16_47_Radicals

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "v₀" => ValuativeRel.valuation
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (v₀ K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "q[" K "]" => Nat.card κ[K]
variable {ψ : (T : Type u) → [Field T] → [Algebra F T] → [FiniteDimensional F T] →
    [IsAbelianGalois F T] → Fˣ →* Gal(T/F)}

set_option maxHeartbeats 1600000 in
/-- Descend the pairing to base-field roots of unity. Compatibility of
the family with embeddings gives the same result in every simple layer. -/
lemma steinberg_pairing (hψ : IsArtinFamily F ψ) (hn : 0 < n)
    (hζ : (primitiveRoots n F).Nonempty) :
    ∃ T : SteinbergSymbol F (rootsOfUnity n F),
      ∀ (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K] [IsAbelianGalois F K]
        (a b : Fˣ) (r : K), r ^ n = algebraMap F K (b : F) →
        IntermediateField.adjoin F ({r} : Set K) = ⊤ →
        algebraMap F K ((T.toFun a b : Fˣ) : F) = ψ K a r / r := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨L,hfd,hgal,hL⟩ := radical_field F hn hζ
  letI := hfd
  letI := hgal
  have hr : ∀ b : Fˣ, ∃ z : L, z ^ n = algebraMap F L (b:F) := by
    intro b
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap F (AlgebraicClosure F) (b:F)) hn
    exact ⟨⟨z,hL b z hz⟩,Subtype.ext hz⟩
  choose z hz using hr
  let S := HilbertSymbol.ofArtin (fun a => ψ L a) z hz
  obtain ⟨ζ,hζ⟩ := hζ
  have hp := (mem_primitiveRoots hn).mp hζ
  have hS : S.IsSourceHilbertSymbol := ⟨⟨ζ,hp⟩,ψ,hψ,fun _ => rfl⟩
  let ι : rootsOfUnity n F → L := fun x => algebraMap F L ((x : Fˣ) : F)
  have hi : Function.Injective ι := fun _ _ h =>
    rootsOfUnity.coe_injective ((algebraMap F L).injective h)
  have hre (a b : Fˣ) : ∃ c : rootsOfUnity n F, ι c = S.toFun a b := by
    obtain ⟨j,_,hj⟩ := (hp.map_of_injective (algebraMap F L).injective).eq_pow_of_pow_eq_one
      (S.toFun_pow_eq_one a b)
    have hpow : (ζ^j)^n = 1 := by rw [pow_right_comm,hp.pow_eq_one,one_pow]
    refine ⟨rootsOfUnity.mkOfPowEq _ hpow, ?_⟩
    change algebraMap F L (ζ^j) = _
    rw [map_pow,hj]
  choose t ht using hre
  have hm (x y : rootsOfUnity n F) : ι (x*y) = ι x * ι y :=
    map_mul (algebraMap F L) ((x:Fˣ):F) ((y:Fˣ):F)
  let T : SteinbergSymbol F (rootsOfUnity n F) := {
    toFun := t
    map_mul_left := fun a b c => hi (by rw [hm,ht,ht,ht,S.mul_left hS])
    map_mul_right := fun a b c => hi (by rw [hm,ht,ht,ht,S.mul_right hS])
    steinberg := fun a h => hi (by rw [ht,S.steinberg hS]; exact (map_one (algebraMap F L)).symm) }
  refine ⟨T, ?_⟩
  intro K _ _ _ _ a b r hr hgen
  let f : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have he : (⊤ : IntermediateField F K) ≤ L.comap f := by
    rw [← hgen,IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
    exact hL b (f r) (by rw [← map_pow,hr,f.commutes])
  let g : K →ₐ[F] L := f.codRestrict L.toSubalgebra
    (fun y => he (show y ∈ (⊤ : IntermediateField F K) from trivial))
  apply (show Function.Injective g from g.injective)
  rw [g.commutes,map_div₀,← hψ.restrict L K g a,NFArtin.restrictAlong_commutes]
  exact (ht a b).trans (S.value_of_root hS a b
    (w := g r) (by rw [← map_pow,hr,g.commutes]))

end LocalField.NFTame
