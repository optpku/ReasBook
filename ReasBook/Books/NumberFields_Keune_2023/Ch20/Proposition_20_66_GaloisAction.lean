/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Proposition_20_66_CompletionProduct
public import NumberFields_Keune_2023.Ch20.Proposition_20_19_Idele
public import NumberFields_Keune_2023.Ch20.Remark_20_54_IdeleExtension
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.Algebra.Group.Action.Units

@[expose] public section

open scoped NumberField
noncomputable section
universe u

namespace NumberField

set_option backward.isDefEq.respectTransparency false

variable {K L : Type u} [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Induce the action on the unit group of the adèle ring. -/
@[implicit_reducible]
noncomputable def mulDistribMulAction_idele
    (smul : MulSemiringAction Gal(L/K) (AdeleRing (𝓞 L) L)) :
    MulDistribMulAction Gal(L/K) (IdeleGroup L) where
  smul g x := Units.map (MulSemiringAction.toRingEquiv Gal(L/K) (AdeleRing (𝓞 L) L) g).toMonoidHom x
  one_smul x := Units.ext (one_smul (Gal(L/K)) x.val)
  mul_smul g h x := Units.ext (mul_smul g h x.val)
  smul_mul g x y := Units.ext (smul_mul' g x.val y.val)
  smul_one g := Units.ext (smul_one g)

set_option maxHeartbeats 1100000 in
/-- The actual relative map and transport action. The compatibility fields
identify the component maps constructed from completions. -/
structure GaloisAdeleExtension (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] where
  adelRingHom : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 L) L
  smul : MulSemiringAction Gal(L/K) (AdeleRing (𝓞 L) L)
  embedding_eq : adelRingHom = AdeleDescent.embed K L
  action_eq : ∀ (σ : Gal(L/K)) (a : AdeleRing (𝓞 L) L),
    @SMul.smul _ _ smul.toSMul σ a = AdeleDescent.liftAdele σ.toRingEquiv.toRingHom a

namespace GaloisAdeleExtension

/-- Galois transport on every completion, restricted to the adèles. -/
@[implicit_reducible]
def galoisAction (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : MulSemiringAction Gal(L/K) (AdeleRing (𝓞 L) L) where
  smul σ a := AdeleDescent.liftAdele σ.toRingEquiv.toRingHom a
  one_smul a := AdeleDescent.liftAdele_id a
  mul_smul σ τ a := AdeleDescent.liftAdele_comp σ.toRingEquiv.toRingHom τ.toRingEquiv.toRingHom a
  smul_mul σ a b := map_mul _ _ _
  smul_one σ := map_one _
  smul_add σ a b := map_add _ _ _
  smul_zero σ := map_zero _

def ofComponentMaps
    (f : AdeleRing (𝓞 K) K →+* AdeleRing (𝓞 L) L)
    (s : MulSemiringAction Gal(L/K) (AdeleRing (𝓞 L) L))
    (hf : f = AdeleDescent.embed K L)
    (hs : ∀ (σ : Gal(L/K)) (a : AdeleRing (𝓞 L) L),
      @SMul.smul _ _ s.toSMul σ a = AdeleDescent.liftAdele σ.toRingEquiv.toRingHom a) :
    GaloisAdeleExtension K L := ⟨f,s,hf,hs⟩

/-- Every finite Galois extension of number fields has this action and embedding. -/
def canonical (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    GaloisAdeleExtension K L :=
  ofComponentMaps (AdeleDescent.embed K L) (galoisAction K L) rfl (fun _ _ => rfl)

def fixedAdeleSubring (E : GaloisAdeleExtension K L) : Subring (AdeleRing (𝓞 L) L) :=
  @FixedPoints.subring (AdeleRing (𝓞 L) L) _ (Gal(L/K)) _ E.smul

/-- Membership in the fixed-point subring `𝔸(L)^G`: an adèle of `L` is fixed exactly when the
Galois action `E.smul` fixes it, `g • a = a` for all `g : Gal(L/K)`. -/
lemma mem_fixedAdeleSubring_iff (E : GaloisAdeleExtension K L) {a : AdeleRing (𝓞 L) L} :
    a ∈ E.fixedAdeleSubring ↔ ∀ g : Gal(L/K), @SMul.smul (Gal(L/K)) (AdeleRing (𝓞 L) L)
      E.smul.toSMul g a = a := Iff.rfl

/-- Fixed adèles descend. -/
theorem embed_range_eq_fixed (E : GaloisAdeleExtension K L) (x : AdeleRing (𝓞 L) L) :
    x ∈ E.fixedAdeleSubring ↔ ∃ a : AdeleRing (𝓞 K) K, E.adelRingHom a = x := by
  rw [mem_fixedAdeleSubring_iff,E.embedding_eq]
  simp only [E.action_eq]
  exact AdeleDescent.fixed_adele_iff x

/-- The relative adèle embedding lands in the fixed-point subring: the image of `𝔸(K)` is
contained in `𝔸(L)^G`. -/
lemma adelRingHom_mem_fixedAdeleSubring (E : GaloisAdeleExtension K L)
    (a : AdeleRing (𝓞 K) K) : E.adelRingHom a ∈ E.fixedAdeleSubring := (E.embed_range_eq_fixed _).mpr ⟨a,rfl⟩

/-- Membership in the fixed-point subring `𝔸(L)^G` coincides with membership in the range of the
relative adèle embedding, by
`GaloisAdeleExtension.embed_range_eq_fixed`. -/
lemma fixedAdeleSubring_le_range (E : GaloisAdeleExtension K L) :
    E.fixedAdeleSubring ≤ E.adelRingHom.range := fun a ha => (E.embed_range_eq_fixed a).mp ha

/-- The image of the relative adèle embedding is contained in the fixed-point subring, i.e.
`𝔸(K) ⊆ 𝔸(L)^G` and this is the forward inclusion of the descent identity and follows from the
lifted form `adelRingHom_mem_fixedAdeleSubring`. -/
lemma range_le_fixedAdeleSubring (E : GaloisAdeleExtension K L) :
    E.adelRingHom.range ≤ E.fixedAdeleSubring := fun a ha => (E.embed_range_eq_fixed a).mpr ha

/-- The induced group homomorphism `J(K) ⟶* J(L)` on idèle groups, obtained from the relative
adèle embedding `𝔸(K) ⟶+* 𝔸(L)` on units. -/
noncomputable def toMonoidHom (E : GaloisAdeleExtension K L) : IdeleGroup K →* IdeleGroup L :=
  Units.map E.adelRingHom.toMonoidHom

/-- The subgroup `𝕁(L)^G` of `G`-fixed idèles of `L`, realized as Mathlib's
`FixedPoints.subgroup` for the faithful idèle action induced from the carried ring action
`E.smul`. -/
def fixedIdeleSubgroup (E : GaloisAdeleExtension K L) : Subgroup (IdeleGroup L) :=
  @FixedPoints.subgroup (Gal(L/K)) (IdeleGroup L) _
    (inferInstanceAs (Group (IdeleGroup L))) (mulDistribMulAction_idele E.smul)

/-- Membership in the fixed idèle subgroup `𝕁(L)^G`: an idèle `x` of `L` is fixed exactly when
each `g : Gal(L/K)` fixes it under the induced idèle action `mulDistribMulAction_idele E.smul`. -/
lemma mem_fixedIdeleSubgroup_iff (E : GaloisAdeleExtension K L) {x : IdeleGroup L} :
    x ∈ E.fixedIdeleSubgroup ↔
      ∀ g : Gal(L/K), @SMul.smul (Gal(L/K)) (IdeleGroup L)
        ((mulDistribMulAction_idele E.smul).toSMul) g x = x := Iff.rfl

/-- The transport homomorphism of idèle groups induced by a Galois automorphism of `L`: the units
of `𝔸(L)` acted on through the ring automorphism attached to `g` by the carried action `E.smul`. -/
noncomputable def smulUnitHom (E : GaloisAdeleExtension K L) (g : Gal(L/K)) :
    IdeleGroup L →* IdeleGroup L :=
  Units.map (@MulSemiringAction.toRingEquiv Gal(L/K) _ (AdeleRing (𝓞 L) L) _ E.smul g).toMonoidHom

/-- The transport homomorphism `smulUnitHom E g` computes the induced idèle action `g • x`. -/
lemma smulUnitHom_apply (E : GaloisAdeleExtension K L) (g : Gal(L/K)) (x : IdeleGroup L) :
    E.smulUnitHom g x = @SMul.smul (Gal(L/K)) (IdeleGroup L)
      ((mulDistribMulAction_idele E.smul).toSMul) g x := rfl

lemma val_mem_fixed_iff (E : GaloisAdeleExtension K L) (x : IdeleGroup L) :
    x.val ∈ E.fixedAdeleSubring ↔ x ∈ E.fixedIdeleSubgroup := by
  rw [mem_fixedAdeleSubring_iff,mem_fixedIdeleSubgroup_iff]
  exact forall_congr' fun g => ⟨fun h => Units.ext h,fun h => congrArg Units.val h⟩

set_option maxHeartbeats 1100000 in
/-- Both an invariant unit and its inverse descend. Injectivity gives the
two inverse laws downstairs. -/
theorem toMonoidHom_range_eq_fixed (E : GaloisAdeleExtension K L) (x : IdeleGroup L) :
    x ∈ E.fixedIdeleSubgroup ↔ ∃ a : IdeleGroup K, E.toMonoidHom a = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (E.embed_range_eq_fixed _).mp ((E.val_mem_fixed_iff x).mpr h)
    obtain ⟨b,hb⟩ := (E.embed_range_eq_fixed _).mp
      ((E.val_mem_fixed_iff x⁻¹).mpr (E.fixedIdeleSubgroup.inv_mem h))
    have hinj : Function.Injective E.adelRingHom := E.embedding_eq.symm ▸ AdeleDescent.embed_injective K L
    have hab : a*b = 1 := hinj (by rw [map_mul,ha,hb,map_one];exact x.val_inv)
    have hba : b*a = 1 := by rw [mul_comm,hab]
    exact ⟨⟨a,b,hab,hba⟩,Units.ext ha⟩
  · rintro ⟨a,rfl⟩
    exact (E.val_mem_fixed_iff _).mp (E.adelRingHom_mem_fixedAdeleSubring a.val)

end GaloisAdeleExtension

end NumberField
