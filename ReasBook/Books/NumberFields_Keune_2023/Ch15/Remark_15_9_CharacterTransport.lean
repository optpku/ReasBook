/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Remark_15_11_Ray
public import NumberFields_Keune_2023.Ch13.Definition_13_53
public import NumberFields_Keune_2023.Ch13.Notation_13_66_Conorm
public import NumberFields_Keune_2023.Ch13.Definition_13_67

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def mapEquiv {F : Type u} [Field F] [NumberField F] (e : K ≃+* F) (𝔪 : Modulus K) :
    Modulus F where
  finitePart := Ideal.map (RingOfIntegers.mapRingEquiv e) 𝔪.finitePart
  finitePart_ne_bot := by
    intro he
    let f := RingOfIntegers.mapRingEquiv e
    have h := 𝔪.finitePart.comap_map_of_bijective f f.bijective
    rw [show Ideal.map f 𝔪.finitePart = ⊥ from he,Ideal.comap_bot_of_injective f f.injective] at h
    exact 𝔪.finitePart_ne_bot h.symm
  infinitePart := {v : InfinitePlace F | v.comap (e : K →+* F) ∈ 𝔪.infinitePart}

lemma back {F : Type u} [Field F] [NumberField F] (e : K ≃+* F) (m : Modulus K) :
    (m.mapEquiv e).mapEquiv e.symm = m := by
  have h : ∀ a b : Modulus K, a.finitePart = b.finitePart → a.infinitePart = b.infinitePart → a = b := by
    rintro ⟨i,hi,s⟩ ⟨j,hj,t⟩ (he : i = j) (ht : s = t)
    subst j t
    rfl
  apply h
  · let f := RingOfIntegers.mapRingEquiv e
    have hg : RingOfIntegers.mapRingEquiv e.symm = f.symm := by ext x; rfl
    change Ideal.map (RingOfIntegers.mapRingEquiv e.symm) (Ideal.map f m.finitePart) = _
    rw [hg,← Ideal.comap_symm, RingEquiv.symm_symm]
    exact m.finitePart.comap_map_of_bijective f f.bijective
  · ext v
    change (v.comap e.symm.toRingHom).comap e.toRingHom ∈ m.infinitePart ↔ _
    have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id K := by ext x; simp
    rw [← InfinitePlace.comap_comp,he,InfinitePlace.comap_id]

end Modulus

variable {K : Type u} [Field K] [NumberField K]

theorem Modulus.finitePart_mapEquiv {F : Type u} [Field F] [NumberField F] (e : K ≃+* F)
    (𝔪 : Modulus K) :
    (𝔪.mapEquiv e).finitePart = Ideal.map (RingOfIntegers.mapRingEquiv e) 𝔪.finitePart := rfl

end NumberField

namespace NumberField.Modulus

namespace DirichletChar

variable {K F : Type u} [Field K] [NumberField K] [Field F] [NumberField F]

def idealMapEquiv (e : K ≃+* F) (𝔪 : Modulus K) :
    𝔪.coprimeSubgroup →* (𝔪.mapEquiv e).coprimeSubgroup where
  toFun I :=
    ⟨Units.mapEquiv ((FractionalIdeal.ringEquivOfRingEquiv K F
      (RingOfIntegers.mapRingEquiv e)).toMulEquiv) I.val, NFTransport.coprime e 𝔪 _ rfl I⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (Units.mapEquiv ((FractionalIdeal.ringEquivOfRingEquiv K F
      (RingOfIntegers.mapRingEquiv e)).toMulEquiv))
  map_mul' I J := by
    apply Subtype.ext
    exact map_mul (Units.mapEquiv ((FractionalIdeal.ringEquivOfRingEquiv K F
      (RingOfIntegers.mapRingEquiv e)).toMulEquiv)) I.val J.val

def primeToSubgroupInv (e : K ≃+* F) (𝔪 : Modulus K) :
    (𝔪.mapEquiv e).coprimeSubgroup →* 𝔪.coprimeSubgroup where
  toFun I := ⟨_,NFTransport.coprime e.symm (𝔪.mapEquiv e) 𝔪
    (congrArg Modulus.finitePart (back e 𝔪).symm) I⟩
  map_one' := Subtype.ext (map_one (NFTransport.ideals e.symm))
  map_mul' I J := Subtype.ext (map_mul (NFTransport.ideals e.symm) I.val J.val)

def mapEquiv (e : K ≃+* F) {𝔪 : Modulus K} (χ : DirichletChar K 𝔪) :
    DirichletChar F (𝔪.mapEquiv e) :=
  QuotientGroup.lift _ ((χ.comp (RayClassGroup.mk 𝔪)).comp (primeToSubgroupInv e 𝔪)) (by
    intro b hb
    have hi : NFTransport.ideals e.symm b.val ∈ 𝔪.raySubgroup := by
      have h := NFTransport.ray e.symm (𝔪.mapEquiv e) ((𝔪.mapEquiv e).mapEquiv e.symm)
        rfl (fun _ hv => hv) b.val hb
      rwa [back] at h
    change χ (RayClassGroup.mk 𝔪 (primeToSubgroupInv e 𝔪 b)) = 1
    rw [show RayClassGroup.mk 𝔪 (primeToSubgroupInv e 𝔪 b) = 1 from
      (QuotientGroup.eq_one_iff _).mpr hi,map_one])

theorem mapEquiv_apply {e : K ≃+* F} {𝔪 : Modulus K} (χ : DirichletChar K 𝔪)
    (I : 𝔪.coprimeSubgroup) :
    χ.mapEquiv e (RayClassGroup.mk (𝔪.mapEquiv e) (idealMapEquiv e 𝔪 I)) =
      χ (RayClassGroup.mk 𝔪 I) := by
  have he : primeToSubgroupInv e 𝔪 (idealMapEquiv e 𝔪 I) = I :=
    Subtype.ext (NFTransport.inverse e I.val)
  exact congrArg (fun b => χ (RayClassGroup.mk 𝔪 b)) he

end DirichletChar

end NumberField.Modulus

namespace NumberField

variable {K F : Type u} [Field K] [NumberField K] [Field F] [NumberField F]

end NumberField
