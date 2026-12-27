/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_81
public import NumberFields_Keune_2023.Ch18.Proposition_18_112
public import NumberFields_Keune_2023.Ch18.Remark_18_113
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.GroupTheory.Index

/-! # Proposition 18.59 · Keune, *Number Fields* -/

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors Pointwise
open Module IsDedekindDomain
namespace NumberField
universe u v
set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
    [FiniteDimensional K L] [IsGalois K L]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "𝔊" => Gal(L/K)
local notation "𝔓" => HeightOneSpectrum (𝓞 K)

namespace ArtinEuler
lemma conjugate_prime (D E : ArtinPrimeData K L) (p : 𝔓) :
    ∃ g : 𝔊, g • (D.above p).asIdeal = (E.above p).asIdeal := by
  letI := (D.above p).isMaximal
  letI := (E.above p).isMaximal
  letI := D.liesOver p
  letI := E.liesOver p
  exact Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal (D.above p).asIdeal
    (E.above p).asIdeal 𝔊

set_option maxHeartbeats 760000 in
lemma transport (D E : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V) (p : 𝔓)
    (g : 𝔊) (hg : g • (D.above p).asIdeal = (E.above p).asIdeal)
    (x : V) (hx : x ∈ artinInertiaFixed D ρ p) :
    ρ g x ∈ artinInertiaFixed E ρ p := by
  rintro ⟨τ,hτ⟩
  have h : g⁻¹ * τ * g ∈ (D.above p).asIdeal.inertia 𝔊 := by
    intro y
    change (g⁻¹ * τ * g) • y - y ∈ (D.above p).asIdeal
    rw [← Ideal.smul_mem_pointwise_smul_iff (a:=g),hg,smul_sub,← mul_smul,
      show g * (g⁻¹ * τ * g) = τ * g by group,mul_smul]
    exact hτ (g • y)
  change ρ τ (ρ g x) = ρ g x
  have he : ρ (g⁻¹ * τ * g) x = x := hx ⟨_,h⟩
  calc
    _ = ρ (τ * g) x := by rw [map_mul];rfl
    _ = ρ (g * (g⁻¹ * τ * g)) x := by rw [show g * (g⁻¹ * τ * g) = τ * g by group]
    _ = ρ g x := by rw [map_mul,Module.End.mul_apply,he]

set_option maxHeartbeats 760000 in
def transporter (D E : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V) (p : 𝔓)
    (g : 𝔊) (hg : g • (D.above p).asIdeal = (E.above p).asIdeal) :
    artinInertiaFixed D ρ p ≃ₗ[ℂ] artinInertiaFixed E ρ p where
  toFun x := ⟨ρ g x.1,transport D E ρ p g hg _ x.2⟩
  invFun y := ⟨ρ g⁻¹ y.1,transport E D ρ p g⁻¹ (by rw [← hg,inv_smul_smul]) _ y.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext (show ρ g⁻¹ (ρ g x.val) = x.val from by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply])
  right_inv x := Subtype.ext (show ρ g (ρ g⁻¹ x.val) = x.val from by
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply])

set_option maxHeartbeats 760000 in
lemma compatible (D E : ArtinPrimeData K L) (p : 𝔓)
    (g : 𝔊) (hg : g • (D.above p).asIdeal = (E.above p).asIdeal) :
    (E.frobenius p * g)⁻¹ * (g * D.frobenius p) ∈ (D.above p).asIdeal.inertia 𝔊 := by
  let Q := (E.above p).asIdeal
  have hσ (y : 𝓞 L) (h : E.frobenius p • y ∈ Q) : y ∈ Q := by
    apply (E.above p).isPrime.mem_of_pow_mem (Ideal.absNorm p.asIdeal)
    simpa using Q.sub_mem h (E.frobenius_spec p y)
  intro y
  change ((E.frobenius p * g)⁻¹ * (g * D.frobenius p)) • y - y ∈ (D.above p).asIdeal
  rw [← Ideal.smul_mem_pointwise_smul_iff (a:=g),hg]
  apply hσ
  rw [← mul_smul,smul_sub,← mul_smul,mul_inv_cancel_left,mul_smul,mul_smul]
  have ht := Ideal.smul_mem_pointwise_smul g _ _ (D.frobenius_spec p y)
  rw [hg,smul_sub,smul_pow'] at ht
  simpa using Q.sub_mem ht (E.frobenius_spec p (g • y))

set_option maxHeartbeats 760000 in
lemma factor_congr {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : Module.End ℂ V) (f' : Module.End ℂ W) (e : V ≃ₗ[ℂ] W)
    (h : ∀ x, e (f x) = f' (e x)) (N : ℕ) (s : ℂ) :
    artinDetLocalFactor f N s = artinDetLocalFactor f' N s := by
  unfold artinDetLocalFactor
  rw [← LinearMap.det_conj _ e]
  apply congrArg Inv.inv
  apply congrArg LinearMap.det
  ext1 x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,map_sub,map_smul,h,e.apply_symm_apply]

set_option maxHeartbeats 760000 in
lemma prime_independent (D E : ArtinPrimeData K L) (ρ : Representation ℂ 𝔊 V)
    (p : 𝔓) (N : ℕ) (s : ℂ) :
    artinDetLocalFactor (action D ρ p) N s = artinDetLocalFactor (action E ρ p) N s := by
  obtain ⟨g,hg⟩ := conjugate_prime D E p
  refine factor_congr _ _ (transporter D E ρ p g hg) (fun x => ?_) N s
  apply Subtype.ext
  let a := E.frobenius p * g
  let b := g * D.frobenius p
  have h : ρ (a⁻¹*b) x.val = x.val := x.2 ⟨_,compatible D E p g hg⟩
  change ρ g (ρ (D.frobenius p) x.val) = ρ (E.frobenius p) (ρ g x.val)
  rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul]
  change ρ b x.val = ρ a x.val
  have he := congrArg (ρ a) h
  rwa [← Module.End.mul_apply,← map_mul,mul_inv_cancel_left] at he

variable (M : IntermediateField K L) [IsGalois K M]

set_option maxHeartbeats 760000 in
def downstairs (D : ArtinPrimeData K L) : ArtinPrimeData K M where
  above p := (D.above p).under (𝓞 M)
  liesOver p := by
    letI := D.liesOver p
    exact Ideal.LiesOver.tower_bot (D.above p).asIdeal ((D.above p).asIdeal.under (𝓞 M)) p.asIdeal
  frobenius p := AlgEquiv.restrictNormalHom M (D.frobenius p)
  frobenius_spec p x := by
    change algebraMap (𝓞 M) (𝓞 L)
      ((AlgEquiv.restrictNormalHom M (D.frobenius p)) • x - x ^ Ideal.absNorm p.asIdeal)
        ∈ (D.above p).asIdeal
    have h : algebraMap (𝓞 M) (𝓞 L) ((AlgEquiv.restrictNormalHom M (D.frobenius p)) • x)
        = D.frobenius p • algebraMap (𝓞 M) (𝓞 L) x := by
      apply Subtype.ext
      exact AlgEquiv.restrictNormalHom_apply M _ x.val
    rw [map_sub,map_pow,h]
    exact D.frobenius_spec _ _

set_option maxHeartbeats 760000 in
lemma inertia_image (D : ArtinPrimeData K L) (p : 𝔓) :
    ((D.above p).asIdeal.inertia 𝔊).map (AlgEquiv.restrictNormalHom M) =
      ((downstairs M D).above p).asIdeal.inertia Gal(M/K) := by
  letI := (D.above p).isMaximal
  apply Ideal.inertia_map_restrictNormalHom (R:=𝓞 K) (D.above p).asIdeal M (𝓞 M)
  · intro σ x; apply Subtype.ext; exact (algebraMap_galRestrict_apply (𝓞 K) σ x).symm
  · intro σ x; apply Subtype.ext; exact (algebraMap_galRestrict_apply (𝓞 K) σ x).symm
  · intro σ x; apply Subtype.ext; exact AlgEquiv.restrictNormalHom_apply M σ x.val

set_option maxHeartbeats 760000 in
lemma invariants_eq (D : ArtinPrimeData K L) (ρ : Representation ℂ Gal(M/K) V) (p : 𝔓) :
    artinInertiaFixed D (ρ.comp (AlgEquiv.restrictNormalHom M)) p =
    artinInertiaFixed (downstairs M D) ρ p := by
  ext x
  constructor
  · intro hx τ
    obtain ⟨g,hg,e⟩ := (inertia_image M D p).ge τ.2
    change ρ τ.1 x = x
    rw [← e]
    exact hx ⟨g,hg⟩
  · intro hx σ
    have h := (inertia_image M D p).le (Subgroup.mem_map_of_mem (AlgEquiv.restrictNormalHom M) σ.2)
    exact hx ⟨_,h⟩
end ArtinEuler
open ArtinEuler

set_option maxHeartbeats 760000 in
theorem artinRepresentationL_inflation (M : IntermediateField K L) [IsGalois K M]
    (D : ArtinPrimeData K L) (E : ArtinPrimeData K M)
    (ρ : Representation ℂ Gal(M/K) V) (s : ℂ) :
    artinRepresentationL D (ρ.comp (AlgEquiv.restrictNormalHom M)) s =
      artinRepresentationL E ρ s := by
  unfold artinRepresentationL
  refine tprod_congr fun p => Eq.trans ?_ (prime_independent (downstairs M D) E ρ p _ s)
  exact factor_congr _ _ (LinearEquiv.ofEq _ _ (invariants_eq M D ρ p)) (fun _ => rfl) _ _

end NumberField

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L] [IsGalois K L]

namespace ArtinLFunction

set_option maxHeartbeats 760000 in
/-- With independent realizations by Euler products, the equality follows from
the inertia and Frobenius comparison and is independent of all local choices. -/
theorem inflation_of_realizes (A : ArtinLFunction K L) (M : IntermediateField K L)
    [IsGalois K M] (B : ArtinLFunction K M) (D : ArtinPrimeData K L)
    (E : ArtinPrimeData K M)
    {X : Type v} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (ρ : Representation ℂ Gal(M/K) X) (s : ℂ)
    (hA : RealizesAt.{u, v} A D s) (hB : RealizesAt.{u, v} B E s) :
    A.toFun ⊤ s (Representation.topCharacter (fun σ =>
      ρ.character (AlgEquiv.restrictNormalHom M σ))) =
    B.toFun ⊤ s (Representation.topCharacter ρ.character) := by
  exact (hA (ρ.comp (AlgEquiv.restrictNormalHom M))).trans
    ((artinRepresentationL_inflation M D E ρ s).trans (hB ρ).symm)

theorem restrict_toFun_top_eq (A : ArtinLFunction K L) (L' : IntermediateField K L)
    [IsGalois K L'] (χ' : Gal(L'/K) → ℂ) (s : ℂ) :
    (A.restrict L').toFun ⊤ s (Representation.topCharacter χ') =
      A.toFun ⊤ s
        (Representation.topCharacter (fun σ ↦ χ' (AlgEquiv.restrictNormalHom L' σ))) :=
  A.inflation_invariant L' χ' s

theorem inflation_invariant_swap (A : ArtinLFunction K L) (L' : IntermediateField K L)
    [IsGalois K L'] (χ' : Gal(L'/K) → ℂ) (s : ℂ) :
    A.toFun ⊤ s
        (Representation.topCharacter (fun σ ↦ χ' (AlgEquiv.restrictNormalHom L' σ))) =
      (A.restrict L').toFun ⊤ s (Representation.topCharacter χ') :=
  (A.inflation_invariant L' χ' s).symm

theorem inflate_inflation_invariant (A : ArtinLFunction K L) (L' : IntermediateField K L)
    [IsGalois K L'] (χ' : ExtensionCharacter K L') (s : ℂ) :
    (A.restrict L').toFun ⊤ s (Representation.topCharacter (fun σ ↦ χ'.toGalois σ)) =
      A.toFun ⊤ s
        (Representation.topCharacter
          (fun σ ↦ (ExtensionCharacter.inflate (AlgEquiv.restrictNormalHom L') χ').toGalois σ)) :=
  A.inflation_invariant L' (fun σ ↦ χ'.toGalois σ) s

end ArtinLFunction

end NumberField
