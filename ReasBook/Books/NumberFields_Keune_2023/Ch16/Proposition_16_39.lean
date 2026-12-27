/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Definition_16_42
public import NumberFields_Keune_2023.Ch16.Proposition_16_35
public import NumberFields_Keune_2023.Ch16.Proposition_16_38
public import Mathlib.Algebra.Group.Units.Hom
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.Complement
import Mathlib.RingTheory.Norm.Transitivity

/-! # Proposition 16.29 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace HilbertSymbol

variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}

theorem steinberg [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [FiniteDimensional F E] [IsAbelianGalois F E]
    (S : HilbertSymbol F E n) (hS : S.IsSourceHilbertSymbol) (α : Fˣ) (hα : α ≠ 1) :
    S.toFun (SteinbergSymbol.oneSub α hα) α = 1 := by
  classical
  obtain ⟨⟨ζ, hζ⟩, ψ, hψ, hArtin⟩ := hS
  have hn : n ≠ 0 := by
    intro hz
    subst n
    have h := S.root_pow α
    rw [pow_zero] at h
    exact hα (Units.ext ((algebraMap F E).injective (by simpa using h.symm)))
  letI : NeZero n := ⟨hn⟩
  let M := IntermediateField.adjoin F {S.root α}
  let γ : M := ⟨S.root α, IntermediateField.mem_adjoin_simple_self F _⟩
  have hγ : γ ^ n = algebraMap F M (α : F) := by
    apply Subtype.ext
    exact S.root_pow α
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hγ
    exact α.ne_zero ((algebraMap F M).injective (by simpa using hγ.symm))
  let G := Gal(M/F)
  let U := rootsOfUnity n M
  let ζM : M := algebraMap F M ζ
  have hζM := hζ.map_of_injective (algebraMap F M).injective
  have hfixed (σ : G) (x : M) (hx : x ^ n = 1) : σ x = x := by
    obtain ⟨i, hi, rfl⟩ := hζM.eq_pow_of_pow_eq_one hx
    rw [map_pow, AlgEquiv.commutes]
  let r (σ : G) : M := σ γ / γ
  have hr (σ : G) : (r σ)^n = 1 := by
    dsimp [r]
    rw [div_pow, ← map_pow, hγ, σ.commutes]
    exact div_self ((map_ne_zero _).mpr α.ne_zero)
  let f : G →* U :=
    { toFun := fun σ ↦ rootsOfUnity.mkOfPowEq (r σ) (hr σ)
      map_one' := by
        apply rootsOfUnity.coe_injective
        change γ / γ = 1
        exact div_self hγ0
      map_mul' := by
        intro σ τ
        apply rootsOfUnity.coe_injective
        change r (σ*τ) = r σ * r τ
        have hτ : τ γ = r τ * γ := (div_mul_cancel₀ _ hγ0).symm
        calc
          r (σ * τ) = (σ (τ γ)) / γ := rfl
          _ = r τ * r σ := by rw [hτ, map_mul, hfixed σ _ (hr τ), mul_div_assoc]
          _ = _ := mul_comm _ _ }
  have hf (σ : G) : ((f σ : U) : Mˣ).val = r σ := rfl
  have hf_inj : Function.Injective f := by
    intro σ τ h
    have hh : σ γ = τ γ := by
      have h' := congrArg (fun u : U ↦ ((u : Mˣ) : M)) h
      simpa only [hf, r, div_left_inj' hγ0] using h'
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext F
    intro x hx
    have hx' : x = S.root α := Set.mem_singleton_iff.mp hx
    subst x
    exact hh
  let H := f.range
  let T : H.RightTransversal := default
  letI : Fintype U := Fintype.ofFinite _
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype T.1 := Fintype.ofFinite _
  let eH : G ≃ H := Equiv.ofBijective f.rangeRestrict ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let eT : H × T.1 ≃ U := Equiv.ofBijective (fun x ↦ (x.1 : U) * x.2.1) T.2
  let e : G × T.1 ≃ U := (Equiv.prodCongr eH (Equiv.refl _)).trans eT
  let b : M := ∏ t : T.1, (1 - ((t.1 : U) : Mˣ).val * γ)
  have hb (σ : G) : σ b = ∏ t : T.1, (1 - (((e (σ,t) : U) : Mˣ).val * γ)) := by
    rw [show b = _ from rfl, map_prod]
    apply Finset.prod_congr rfl
    intro t _
    have ht : (((t.1 : U) : Mˣ).val)^n = 1 := by exact congrArg Units.val t.1.prop
    have hσγ : σ γ = r σ * γ := (div_mul_cancel₀ _ hγ0).symm
    have hcoe : (((e (σ,t) : U) : Mˣ).val) = r σ * (((t.1 : U) : Mˣ).val) := rfl
    rw [map_sub, map_one, map_mul, hfixed σ _ ht, hcoe, hσγ]
    ring
  have hall : (∏ u : U, (1 - (u : Mˣ).val * γ)) = 1 - algebraMap F M (α : F) := by
    let g (i : Fin n) : U := rootsOfUnity.mkOfPowEq (ζM ^ (i : ℕ)) (by
      rw [pow_right_comm, hζM.pow_eq_one, one_pow])
    have hbij : Function.Bijective g := by
      constructor
      · intro i j hij
        apply Fin.ext
        exact hζM.pow_inj i.isLt j.isLt (congrArg (fun u : U ↦ ((u : Mˣ) : M)) hij)
      · intro u
        obtain ⟨i, hi, h⟩ := hζM.eq_pow_of_pow_eq_one (congrArg Units.val u.prop)
        refine ⟨⟨i, hi⟩, rootsOfUnity.coe_injective h⟩
    let eU := Equiv.ofBijective g hbij
    have hpoly := congrArg (Polynomial.eval (1 : M))
      (X_pow_sub_C_eq_prod hζM (Nat.pos_of_ne_zero hn) hγ)
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_C,
      Polynomial.eval_prod] at hpoly
    rw [← Fin.prod_univ_eq_prod_range] at hpoly
    exact (Fintype.prod_equiv eU _ _ (fun _ ↦ rfl)).symm.trans hpoly.symm
  have hnorm : Algebra.norm F b = (SteinbergSymbol.oneSub α hα : F) := by
    apply (algebraMap F M).injective
    rw [Algebra.norm_eq_prod_automorphisms, SteinbergSymbol.coe_oneSub, map_sub, map_one]
    calc
      ∏ σ : G, σ b = ∏ σ : G, ∏ t : T.1, (1 - (((e (σ,t) : U) : Mˣ).val * γ)) :=
        Finset.prod_congr rfl (fun σ _ ↦ hb σ)
      _ = _ := by
        rw [← Fintype.prod_prod_type']
        exact (Fintype.prod_equiv e _ _ (fun _ ↦ rfl)).trans hall
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, Algebra.norm_zero] at hnorm
    exact (SteinbergSymbol.oneSub α hα).ne_zero hnorm.symm
  have hmem : SteinbergSymbol.oneSub α hα ∈ Algebra.normGroup F M :=
    ⟨Units.mk0 b hb0, Units.ext hnorm⟩
  rw [← hψ.ker_eq_normGroup M] at hmem
  have hfix : ψ M (SteinbergSymbol.oneSub α hα) = 1 := hmem
  have hre := hψ.consistency E M (SteinbergSymbol.oneSub α hα)
  have hfixγ := congrArg (fun f : Gal(M/F) ↦ (f γ : E)) (hre.symm.trans hfix)
  rw [AlgEquiv.restrictNormalHom_apply] at hfixγ
  rw [S.toFun_eq, hArtin, hfixγ]
  exact div_self (fun h ↦ hγ0 (Subtype.ext h))

/-- The Steinberg unit `1 - α` is stable under a ring homomorphism of fields: mapping
`SteinbergSymbol.oneSub α hα` along `f` gives the Steinberg unit of `f α`, provided `f α ≠ 1`.
This is the transport companion for the Steinberg relation. -/
theorem oneSub_map {F' : Type u} [Field F'] (f : F →+* F') (α : Fˣ) (hα : α ≠ 1)
    (hfα : Units.map f.toMonoidHom α ≠ 1) :
    Units.map f.toMonoidHom (SteinbergSymbol.oneSub α hα) =
      SteinbergSymbol.oneSub (Units.map f.toMonoidHom α) hfα := by
  apply Units.ext
  change f (1 - (α : F)) = 1 - f (α : F)
  rw [map_sub, map_one]

theorem realQuadratic_steinberg (α : ℝˣ) (hα : α ≠ 1) :
    realQuadratic.toFun (SteinbergSymbol.oneSub α hα) α = 1 := by
  rw [realQuadratic_toFun_eq_one_iff, SteinbergSymbol.coe_oneSub]
  by_cases ha : 0 < (α : ℝ)
  · exact Or.inr ha
  · exact Or.inl (sub_pos.mpr (lt_of_le_of_lt (le_of_not_gt ha) zero_lt_one))

end HilbertSymbol
