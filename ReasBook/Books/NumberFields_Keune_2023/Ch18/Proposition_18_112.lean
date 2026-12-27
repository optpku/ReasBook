/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_124_ArtinLFunction
public import NumberFields_Keune_2023.Ch18.Proposition_18_109
public import NumberFields_Keune_2023.Ch18.Theorem_18_122
public import NumberFields_Keune_2023.Ch18.Corollary_18_124_InducedCharacter
public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Trace

/-! # Proposition 18.58 · Keune, *Number Fields* -/

@[expose] public noncomputable section
open scoped NumberField
open Module IsDedekindDomain
namespace NumberField
namespace ArtinEuler
universe u v w
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
local notation "𝔊" => Gal(L/K)
local notation "𝔓" => HeightOneSpectrum (𝓞 K)

abbrev action (D : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V) (p : 𝔓) :
    Module.End ℂ (artinInertiaFixed D ρ p) :=
  (ρ (D.frobenius p)).restrict (artinFrobenius_preserves_inertiaFixed D ρ p)

set_option maxHeartbeats 600000 in
def pairEquiv (D : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V)
    (τ : Representation ℂ 𝔊 W) (p : 𝔓) :
    artinInertiaFixed D (ρ.prod τ) p ≃ₗ[ℂ]
      (artinInertiaFixed D ρ p × artinInertiaFixed D τ p) where
  toFun x :=
    (⟨x.1.1, fun σ => congrArg Prod.fst (x.2 σ)⟩,
     ⟨x.1.2, fun σ => congrArg Prod.snd (x.2 σ)⟩)
  invFun x := ⟨(x.1.1,x.2.1),fun σ => Prod.ext (x.1.2 σ) (x.2.2 σ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma local_mul (D : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V)
    (τ : Representation ℂ 𝔊 W) (p : 𝔓) (N : ℕ) (s : ℂ) :
    artinDetLocalFactor (action D (ρ.prod τ) p) N s =
      artinDetLocalFactor (action D ρ p) N s * artinDetLocalFactor (action D τ p) N s := by
  let e := pairEquiv D ρ τ p
  unfold artinDetLocalFactor
  rw [← mul_inv,← LinearMap.det_prodMap,← LinearMap.det_conj _ e]
  congr 2

lemma action_fin (D : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V) (p : 𝔓) :
    ∃ m : ℕ, 0 < m ∧ action D ρ p ^ m = 1 := by
  refine ⟨orderOf (D.frobenius p),orderOf_pos _,?_⟩
  unfold action
  rw [Module.End.pow_restrict]
  ext x
  change (ρ (D.frobenius p) ^ orderOf (D.frobenius p)) x.val = x.val
  rw [← map_pow,pow_orderOf_eq_one,map_one]
  rfl

lemma convergence (D : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V)
    {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p => artinDetLocalFactor (action D ρ p) (Ideal.absNorm p.asIdeal) s) :=
  (artinDetLocalFactor_absolutely_multipliable K (fun p => artinInertiaFixed D ρ p)
    (action D ρ) (action_fin D ρ) (finrank ℂ V) (fun _ => Submodule.finrank_le _) s hs).2

lemma char_sum (ρ : Representation ℂ 𝔊 V) (τ : Representation ℂ 𝔊 W) :
    (ρ.prod τ).character = ρ.character + τ.character :=
  funext fun g => LinearMap.trace_prodMap' (ρ g) (τ g)
end ArtinEuler

open ArtinEuler

set_option maxHeartbeats 600000 in
theorem artinRepresentationL_prod
    {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (D : ArtinPrimeData K L) (ρ : Representation ℂ Gal(L/K) V)
    (ρ' : Representation ℂ Gal(L/K) W) {s : ℂ} (hs : 1 < s.re) :
    artinRepresentationL D (ρ.prod ρ') s =
      artinRepresentationL D ρ s * artinRepresentationL D ρ' s := by
  unfold artinRepresentationL
  rw [← (convergence D ρ hs).tprod_mul (convergence D ρ' hs)]
  exact tprod_congr fun p => local_mul D ρ ρ' p _ _

namespace ArtinLFunction

universe u v
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The abstract value family agrees with the Euler product at the represented characters.
The induction and trivial-character rules alone do not specify arbitrary character values. -/
def RealizesAt (A : ArtinLFunction K L) (D : ArtinPrimeData K L) (s : ℂ) : Prop :=
  ∀ {X : Type v} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (ρ : Representation ℂ Gal(L/K) X),
    A.toFun ⊤ s (Representation.topCharacter ρ.character) = artinRepresentationL D ρ s

set_option maxHeartbeats 600000 in
theorem toFun_add (A : ArtinLFunction K L) (χ χ' : Gal(L/K) → ℂ) (s : ℂ)
    {V W : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (D : ArtinPrimeData K L) (hA : RealizesAt.{u, v} A D s)
    (ρ : Representation ℂ Gal(L/K) V) (ρ' : Representation ℂ Gal(L/K) W)
    (h : ρ.character = χ) (h' : ρ'.character = χ') (hs : 1 < s.re) :
    A.toFun ⊤ s (Representation.topCharacter (χ + χ')) =
      A.toFun ⊤ s (Representation.topCharacter χ) *
        A.toFun ⊤ s (Representation.topCharacter χ') := by
  rw [← h,← h',← char_sum,hA (ρ.prod ρ'),hA ρ,hA ρ',artinRepresentationL_prod D ρ ρ' hs]

end ArtinLFunction
end NumberField
