/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_38_SUnitSplit
public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Product
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public noncomputable section
universe u
open scoped NumberField
open IsDedekindDomain
namespace NumberField.NFSKummer
set_option backward.isDefEq.respectTransparency false

abbrev PowQ (n : ℕ) (A : Type*) [CommGroup A] := A ⧸ (powMonoidHom n : A →* A).range
abbrev Zn (n : ℕ) := Multiplicative (ZMod n)

variable {A B : Type*} [CommGroup A] [CommGroup B]
def changeQ (n : ℕ) (e : A ≃* B) : PowQ n A ≃* PowQ n B :=
  QuotientGroup.congr _ _ e (by
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,(map_pow e x n).symm⟩
    · rintro ⟨x,rfl⟩
      refine ⟨_,⟨e.symm x,rfl⟩,?_⟩
      change e ((e.symm x)^n) = x^n
      rw [map_pow,e.apply_symm_apply])

def prodQ (n : ℕ) (A B : Type*) [CommGroup A] [CommGroup B] :
    PowQ n (A × B) ≃* PowQ n A × PowQ n B :=
  (QuotientGroup.quotientMulEquivOfEq (show (powMonoidHom n : A × B →* A × B).range =
    (powMonoidHom n : A →* A).range.prod (powMonoidHom n : B →* B).range from by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨⟨a.1,rfl⟩,⟨a.2,rfl⟩⟩
      · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
        exact ⟨(a,b),Prod.ext ha hb⟩)).trans (QuotientGroup.prodMulEquiv _ _)

def cycQ (n : ℕ) (G : Type*) [CommGroup G] [IsCyclic G]
    (he : (powMonoidHom n : G →* G).range.index = n) : PowQ n G ≃* Zn n := by
  letI : IsCyclic (PowQ n G) := isCyclic_of_surjective
    (QuotientGroup.mk' (powMonoidHom n : G →* G).range) (QuotientGroup.mk'_surjective _)
  exact mulEquivOfCyclicCardEq (he.trans (Nat.card_zmod n).symm)

def vectorQ (n : ℕ) (ι : Type*) :
    PowQ n (Multiplicative (ι → ℤ)) ≃* (ι → Zn n) :=
  (changeQ n (MulEquiv.piMultiplicative fun _ : ι => ℤ)).trans
    ((QuotientGroup.mulEquivPiModRangePowMonoidHom (fun _ : ι => Multiplicative ℤ) n).trans
      (MulEquiv.piCongrRight fun _ => cycQ n _ (NFPower.index_Z n)))

def sumFun (ι κ G : Type*) [CommGroup G] : (ι ⊕ κ → G) ≃* (ι → G) × (κ → G) where
  __ := Equiv.sumArrowEquivProdArrow ι κ G
  map_mul' _ _ := rfl

def singleton (G : Type*) [CommGroup G] : G ≃* (Unit → G) where
  toFun a _ := a
  invFun f := f ()
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {K : Type u} [Field K] [NumberField K]

lemma integral_torsion {n : ℕ} (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty) :
    (powMonoidHom n : Units.torsion K →* Units.torsion K).range.index = n := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := hζ
  have h : n ∣ Nat.card (Units.torsion K) :=
    Units.dvd_torsionOrder_of_isPrimitiveRoot ((mem_primitiveRoots hn).mp hζ)
  rw [IsCyclic.index_powMonoidHom_range,Nat.gcd_eq_right h]

set_option maxHeartbeats 1600000 in
lemma power_coordinates {n : ℕ} (hn : 0 < n) (hζ : (primitiveRoots n K).Nonempty)
    (s : Finset (HeightOneSpectrum (𝓞 K))) :
    Nonempty (PowQ n (Set.unit (↑s : Set (HeightOneSpectrum (𝓞 K))) K) ≃*
      Multiplicative (Fin (s.card + Fintype.card (InfinitePlace K)) → ZMod n)) := by
  obtain ⟨e⟩ := sunit_split s
  obtain ⟨f⟩ := integral_split K
  let b := (changeQ n f).trans ((prodQ n _ _).trans (MulEquiv.prodCongr
    ((cycQ _ _ (integral_torsion hn hζ)).trans (singleton _)) (vectorQ n _)))
  let c := (changeQ n e).trans ((prodQ n _ _).trans (MulEquiv.prodCongr b (vectorQ n _)))
  let d := (MulEquiv.prodCongr (sumFun Unit (Fin (Units.rank K)) (Zn n)).symm
    (MulEquiv.refl (s → Zn n))).trans (sumFun _ _ _).symm
  let j := Fintype.equivOfCardEq (α := (Unit ⊕ Fin (Units.rank K)) ⊕ ↥s)
    (β := Fin (s.card + Fintype.card (InfinitePlace K))) (by
      have h : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
      simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_coe,Units.rank]
      omega)
  exact ⟨c.trans (d.trans ((MulEquiv.arrowCongr j (MulEquiv.refl _)).trans
    (MulEquiv.piMultiplicative _).symm))⟩

end NumberField.NFSKummer
