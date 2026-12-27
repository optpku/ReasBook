/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import NumberFields_Keune_2023.Ch14.Proposition_14_28_ArtinClassGroup
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import NumberFields_Keune_2023.Ch19.Example_19_69_Conorm
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Galois.Notation

@[expose] public section

open scoped NumberField nonZeroDivisors

universe u

namespace NumberField

structure StarAction (K₀ K L : Type u) [Field K₀] [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L]
    [IsGalois K₀ K] (HK HL : Type u) [Group HK] [Group HL] (ι : Type u) [Preorder ι]
    [IsDirectedOrder ι] (S : ConormSystem K L HK HL ι) where
  /-- The twisting action `τ*` of `Gal(K : K₀)` on the character group `H(K)`, as a group
  homomorphism `Gal(K/K₀) →* MulAut HK`. -/
  star : Gal(K/K₀) →* MulAut HK
  /-- The twisting action `τ*` of `Gal(K : K₀)` on the character group `H(L)`, as a group
  homomorphism `Gal(K/K₀) →* MulAut HL`; it is the companion of `star` on the target of the
  conorm. -/
  starL : Gal(L/K₀) →* MulAut HL

  star_spec : ∀ (τ : Gal(K/K₀)) (τ' : Gal(L/K₀)),
    (∀ x : K, τ' (algebraMap K L x) = algebraMap K L (τ x)) →
      ∀ x : HK, S.conorm (star τ x) = starL τ' (S.conorm x)
  /-- The defining law of the twisting action on the levels of the conorm system: `τ*` sends the
  level `H_𝔪ᵢ(K) = S.levelHK i` onto the level of the modulus transported by `τ`, so that for every
  level `𝔪ᵢ` there is a level `𝔪ⱼ` with `τ*(H_𝔪ᵢ(K)) = H_𝔪ⱼ(K)`. -/
  star_level : ∀ (τ : Gal(K/K₀)) (i : ι),
    ∃ j : ι, (S.levelHK i).map (star τ).toMonoidHom = S.levelHK j

namespace StarAction

variable {K₀ K L : Type u} [Field K₀] [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L] [IsGalois K₀ K]
variable {HK HL : Type u} [Group HK] [Group HL] {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
variable {S : ConormSystem K L HK HL ι}

def ofStar (star : Gal(K/K₀) →* MulAut HK) (starL : Gal(L/K₀) →* MulAut HL)
    (star_spec : ∀ (τ : Gal(K/K₀)) (τ' : Gal(L/K₀)),
      (∀ x : K, τ' (algebraMap K L x) = algebraMap K L (τ x)) →
        ∀ x : HK, S.conorm (star τ x) = starL τ' (S.conorm x))
    (star_level : ∀ (τ : Gal(K/K₀)) (i : ι),
      ∃ j : ι, (S.levelHK i).map (star τ).toMonoidHom = S.levelHK j) :
    StarAction K₀ K L HK HL ι S :=
  ⟨star, starL, star_spec, star_level⟩

def IsInvariant (A : StarAction K₀ K L HK HL ι S) (X : Subgroup HK) : Prop :=
  ∀ τ : Gal(K/K₀), X.map (A.star τ).toMonoidHom = X

/-- Unfolding of `StarAction.IsInvariant`: the twisting action fixes `X` exactly when
`X.map (A.star τ).toMonoidHom = X` for every `τ ∈ Gal(K : K₀)`. -/
theorem isInvariant_iff (A : StarAction K₀ K L HK HL ι S) (X : Subgroup HK) :
    A.IsInvariant X ↔ ∀ τ : Gal(K/K₀), X.map (A.star τ).toMonoidHom = X := Iff.rfl

/-- Membership form of `StarAction.IsInvariant`: if the twisting action fixes `X`, then for every
`τ ∈ Gal(K : K₀)` the twisted character `A.star τ x` lies in `X` exactly when `x` does. -/
theorem mem_iff_of_isInvariant (A : StarAction K₀ K L HK HL ι S) {X : Subgroup HK}
    (hX : A.IsInvariant X) (τ : Gal(K/K₀)) (x : HK) : A.star τ x ∈ X ↔ x ∈ X := by
  conv => lhs; arg 1; rw [← hX τ]
  exact ⟨fun ⟨y,hy,e⟩ => (A.star τ).injective e ▸ hy, fun h => ⟨x,h,rfl⟩⟩

/-- The conorm-equivariance of the twisting action, as an accessor for a given `StarAction`: for a
prolongation `τ' ∈ Gal(L/K₀)` of `τ ∈ Gal(K : K₀)`, the conorm intertwines the twisting actions,
`ν_L^K(τ* x) = τ'*(ν_L^K x)`. -/
theorem conorm_star (A : StarAction K₀ K L HK HL ι S) (τ : Gal(K/K₀)) (τ' : Gal(L/K₀))
    (hτ' : ∀ x : K, τ' (algebraMap K L x) = algebraMap K L (τ x)) (x : HK) :
    S.conorm (A.star τ x) = A.starL τ' (S.conorm x) := A.star_spec τ τ' hτ' x

theorem map_hlk_eq (A : StarAction K₀ K L HK HL ι S) (τ : Gal(K/K₀)) (τ' : Gal(L/K₀))
    (hτ' : ∀ x : K, τ' (algebraMap K L x) = algebraMap K L (τ x)) :
    S.HLK.map (A.star τ).toMonoidHom = S.HLK := by
  have eq (x : HK) : A.star τ x ∈ S.HLK ↔ x ∈ S.HLK := by
    change S.conorm (A.star τ x) = 1 ↔ S.conorm x = 1
    rw [A.star_spec τ τ' hτ', map_eq_one_iff _ (A.starL τ').injective]
  ext y
  obtain ⟨x,rfl⟩ := (A.star τ).surjective y
  rw [eq]
  exact ⟨fun ⟨z,hz,e⟩ => (A.star τ).injective e ▸ hz, fun h => ⟨x,h,rfl⟩⟩

end StarAction

structure ConjugationAction (K₀ K L : Type u) [Field K₀] [Field K] [Field L] [Algebra K₀ K]
    [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L] where
  /-- The conjugation action `f_τ` of `Gal(K : K₀)` on `Gal(L : K)`, as a group homomorphism
  `Gal(K/K₀) →* MulAut Gal(L/K)`. -/
  conj : Gal(K/K₀) →* MulAut Gal(L/K)

  conj_spec : ∀ (τ : Gal(K/K₀)) (τ' : Gal(L/K₀)),
    (∀ x : K, τ' (algebraMap K L x) = algebraMap K L (τ x)) →
      ∀ (σ : Gal(L/K)) (y : L), conj τ σ y = τ' (σ (τ'.symm y))

namespace ConjugationAction

variable {K₀ K L : Type u} [Field K₀] [Field K] [Field L] [Algebra K₀ K] [Algebra K L]
  [Algebra K₀ L] [IsScalarTower K₀ K L]

/-- Constructor for the conjugation action: a group homomorphism `Gal(K/K₀) →* MulAut Gal(L/K)`
together with the law that its value on a prolongation of `τ` is conjugation by that prolongation
is exactly the data of a `ConjugationAction`. -/
def ofConj (conj : Gal(K/K₀) →* MulAut Gal(L/K))
    (conj_spec : ∀ (τ : Gal(K/K₀)) (τ' : Gal(L/K₀)),
      (∀ x : K, τ' (algebraMap K L x) = algebraMap K L (τ x)) →
        ∀ (σ : Gal(L/K)) (y : L), conj τ σ y = τ' (σ (τ'.symm y))) :
    ConjugationAction K₀ K L :=
  ⟨conj, conj_spec⟩

/-- The defining law of a conjugation action, as an accessor for a given `ConjugationAction`: for a
prolongation `τ' ∈ Gal(L/K₀)` of `τ ∈ Gal(K : K₀)`, the value of `B.conj τ` is conjugation by
`τ'`. -/
theorem apply_eq_conj_of_prolongation (B : ConjugationAction K₀ K L) (τ : Gal(K/K₀))
    (τ' : Gal(L/K₀)) (hτ : ∀ x : K, τ' (algebraMap K L x) = algebraMap K L (τ x))
    (σ : Gal(L/K)) (y : L) : B.conj τ σ y = τ' (σ (τ'.symm y)) := B.conj_spec τ τ' hτ σ y

end ConjugationAction

structure ArtinClassTwisting (K₀ K L : Type u) [Field K₀] [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L]
    [IsGalois K₀ K] (HK HL : Type u) [Group HK] [Group HL] (ι : Type u) [Preorder ι]
    [IsDirectedOrder ι] (S : ConormSystem K L HK HL ι) (A : StarAction K₀ K L HK HL ι S)
    (𝔪 : Modulus K) where
  /-- The twisting action of `Gal(K : K₀)` on the Artin class group `Cℓ_𝔪(L : K)`, as a group
  homomorphism `Gal(K/K₀) →* MulAut (𝔪.artinClassGroup L)`. -/
  star : Gal(K/K₀) →* MulAut (𝔪.artinClassGroup L)
  /-- The level `𝔪` is preserved by the twisting action, in the form in which the preservation is
  used: every level of the conorm system with modulus `𝔪` is mapped onto itself by `τ*`. -/
  star_spec : ∀ (τ : Gal(K/K₀)) (i : ι), S.levelK i = 𝔪 →
    (S.levelHK i).map (A.star τ).toMonoidHom = S.levelHK i

namespace ArtinClassTwisting

variable {K₀ K L : Type u} [Field K₀] [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K₀ K] [Algebra K L] [Algebra K₀ L] [IsScalarTower K₀ K L] [IsGalois K₀ K]
variable {HK HL : Type u} [Group HK] [Group HL] {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
variable {S : ConormSystem K L HK HL ι} {A : StarAction K₀ K L HK HL ι S} {𝔪 : Modulus K}

def ofStar (star : Gal(K/K₀) →* MulAut (𝔪.artinClassGroup L))
    (star_spec : ∀ (τ : Gal(K/K₀)) (i : ι), S.levelK i = 𝔪 →
      (S.levelHK i).map (A.star τ).toMonoidHom = S.levelHK i) :
    ArtinClassTwisting K₀ K L HK HL ι S A 𝔪 :=
  ⟨star, star_spec⟩

theorem map_level_eq (C : ArtinClassTwisting K₀ K L HK HL ι S A 𝔪) (τ : Gal(K/K₀)) (i : ι)
    (hi : S.levelK i = 𝔪) : (S.levelHK i).map (A.star τ).toMonoidHom = S.levelHK i := C.star_spec τ i hi

end ArtinClassTwisting

end NumberField

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def IsDualArtinIso (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) {HK HL : Type u} [Group HK] [Group HL]
    {ι : Type u} [Preorder ι] [IsDirectedOrder ι] (S : ConormSystem K L HK HL ι)
    (ρ : S.HLK ≃* 𝔪.artinCharacters L φ) (e : (Gal(L/K) →* ℂˣ) ≃* S.HLK) : Prop :=
  ∀ (ξ : Gal(L/K) →* ℂˣ) (I : 𝔪.coprimeSubgroup),
    (ρ (e ξ) : DirichletChar K 𝔪) (RayClassGroup.mk 𝔪 I) =
      ξ (φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ))

/-- Elimination form of `Modulus.IsDualArtinIso`: at the level `𝔪` the dual Artin isomorphism is
the pullback of characters along the reciprocity map, `(ρ (e ξ))(𝔞) = ξ(φ 𝔞)`. -/
theorem IsDualArtinIso.apply {𝔪 : Modulus K} {L : Type u} [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} {HK HL : Type u} [Group HK] [Group HL]
    {ι : Type u} [Preorder ι] [IsDirectedOrder ι] {S : ConormSystem K L HK HL ι}
    {ρ : S.HLK ≃* 𝔪.artinCharacters L φ} {e : (Gal(L/K) →* ℂˣ) ≃* S.HLK}
    (he : 𝔪.IsDualArtinIso L φ S ρ e) (ξ : Gal(L/K) →* ℂˣ) (I : 𝔪.coprimeSubgroup) :
    (ρ (e ξ) : DirichletChar K 𝔪) (RayClassGroup.mk 𝔪 I) =
      ξ (φ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) := he ξ I

def IsArtinClassIso (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (e : 𝔪.artinClassGroup L ≃* Gal(L/K)) :
    Prop :=
  ∀ 𝔞 : 𝔪.coprimeSubgroup, e (artinClassGroup.mk 𝔪 L 𝔞) = φ (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-- Elimination form of `Modulus.IsArtinClassIso`: the Artin isomorphism takes the class of a
fractional ideal `𝔞 ∈ 𝕀^𝔪(K)` to the value `φ 𝔞` of the reciprocity map. -/
theorem IsArtinClassIso.apply {𝔪 : Modulus K} {L : Type u} [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} {e : 𝔪.artinClassGroup L ≃* Gal(L/K)}
    (he : 𝔪.IsArtinClassIso L φ e) (𝔞 : 𝔪.coprimeSubgroup) :
    e (artinClassGroup.mk 𝔪 L 𝔞) = φ (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := he 𝔞

end Modulus

end NumberField
