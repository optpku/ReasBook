/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_SUnits
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import NumberFields_Keune_2023.Ch11.Theorem_11_42_Group
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.SInteger

@[expose] public noncomputable section
universe u
open scoped NumberField WithZero nonZeroDivisors
open IsDedekindDomain Module
namespace NumberField.NFSKummer
open NFHasse
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
lemma exact_split {A G M : Type*} [CommGroup A] [CommGroup G] [AddCommGroup M]
    [Module.Free ℤ M] (i : Additive A →+ Additive G) (p : Additive G →+ M)
    (hi : Function.Injective i) (he : i.range = p.ker) (hp : Function.Surjective p) :
    Nonempty (G ≃* A × Multiplicative M) := by
  obtain ⟨s,hs⟩ := p.toIntLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  let F := p.toMultiplicativeRight
  let S := s.toAddMonoidHom.toMultiplicativeLeft
  have h (x) : F (S x) = x :=
    congrArg Multiplicative.ofAdd (LinearMap.congr_fun hs x.toAdd)
  obtain ⟨e⟩ := NFUnits.split F S h
  let g : A →* F.ker :=
    { toFun := fun x => ⟨(i (Additive.ofMul x)).toMul,by
        change p (i (Additive.ofMul x)) = 0
        rw [← AddMonoidHom.mem_ker,← he]
        exact ⟨_,rfl⟩⟩
      map_one' := Subtype.ext (congrArg Additive.toMul i.map_zero)
      map_mul' := fun a b => Subtype.ext (congrArg Additive.toMul
        (i.map_add (Additive.ofMul a) (Additive.ofMul b))) }
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      exact Additive.ofMul.injective (hi (congrArg (fun x : F.ker => Additive.ofMul x.val) h))
    · intro y
      have hy : Additive.ofMul y.val ∈ p.ker := y.property
      rw [← he] at hy
      obtain ⟨a,ha⟩ := hy
      exact ⟨a.toMul,Subtype.ext (congrArg Additive.toMul ha)⟩
  exact ⟨e.trans (MulEquiv.prodCongr (MulEquiv.ofBijective g hg).symm (MulEquiv.refl _))⟩

set_option maxHeartbeats 1800000 in
lemma lattice_split {A G ι : Type*} [CommGroup A] [CommGroup G] [Fintype ι]
    (i : Additive A →+ Additive G) (p : Additive G →+ (ι → ℤ))
    (hi : Function.Injective i) (he : i.range = p.ker)
    (hl : ∃ n : ℕ, n ≠ 0 ∧ ∃ y : (ι → ℤ) →+ Additive G, ∀ f, p (y f) = n • f) :
    Nonempty (G ≃* A × Multiplicative (ι → ℤ)) := by
  let P := p.toIntLinearMap
  let r := P.rangeRestrict.toAddMonoidHom
  have he' : i.range = r.ker := by
    rw [he]
    ext x
    change p x = 0 ↔ r x = 0
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  obtain ⟨e⟩ := exact_split i r hi he' (LinearMap.range_eq_top.mp P.range_rangeRestrict)
  obtain ⟨n,hn,y,hy⟩ := hl
  let g := P.rangeRestrict.comp y.toIntLinearMap
  have hg : Function.Injective g := by
    intro a b hab
    have h : p (y a) = p (y b) := congrArg Subtype.val hab
    rw [hy,hy] at h
    funext j
    have hj := congrFun h j
    simp only [Pi.smul_apply,Int.nsmul_eq_mul] at hj
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hn) hj
  obtain ⟨u⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective hg))
  exact ⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl _) u.toAddEquiv.toMultiplicative)⟩

variable {K : Type u} [Field K] [NumberField K]

open scoped Classical in
lemma sunit_eq (t : Finset (HeightOneSpectrum (𝓞 K))) :
    Set.unit (↑t : Set (HeightOneSpectrum (𝓞 K))) K = (divisor t).ker := by
  ext a
  rw [unit_criterion]
  change (∀ p ∉ t, p.valuation K (a:K) = 1) ↔ _
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [Modulus.valuation_toPrincipalIdeal,← WithZero.exp_zero,WithZero.exp_inj,neg_eq_zero]
  exact Multiplicative.toAdd.injective.eq_iff

lemma sunit_split (t : Finset (HeightOneSpectrum (𝓞 K))) :
    Nonempty (Set.unit (↑t : Set (HeightOneSpectrum (𝓞 K))) K ≃*
      (𝓞 K)ˣ × Multiplicative (t → ℤ)) := by
  rw [sunit_eq]
  exact lattice_split (regular t) (valuation_vector t)
    (regular_inj t) (regular_exact t) (lift_coordinates t)

set_option maxHeartbeats 1800000 in
lemma integral_split (K : Type u) [Field K] [NumberField K] :
    Nonempty ((𝓞 K)ˣ ≃* Units.torsion K × Multiplicative (Fin (Units.rank K) → ℤ)) := by
  let T := Units.torsion K
  let i := T.subtype.toAdditive
  let p := (QuotientGroup.mk' T).toAdditive
  have he : i.range = p.ker := by
    ext a
    change (∃ x : Additive T, i x = a) ↔ QuotientGroup.mk' T a.toMul = 1
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact ⟨by rintro ⟨x,rfl⟩;exact x.toMul.property,fun h => ⟨Additive.ofMul ⟨a.toMul,h⟩,rfl⟩⟩
  obtain ⟨e⟩ := exact_split i p (fun _ _ h => Additive.toMul.injective (Subtype.ext
    (congrArg Additive.toMul h))) he (QuotientGroup.mk'_surjective T)
  exact ⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl _)
    (Units.basisModTorsion K).equivFun.toAddEquiv.toMultiplicative)⟩

end NumberField.NFSKummer
