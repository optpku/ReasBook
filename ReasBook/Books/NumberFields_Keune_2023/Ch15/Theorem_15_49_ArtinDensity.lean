/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_48_Density
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_RayDual
public import NumberFields_Keune_2023.Ch14.Corollary_14_60_Dual

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFChebotarev
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus Modulus.NFDensity NFChange NFReciprocity ArtinAtModulus

variable [FiniteDimensional K L] [IsAbelianGalois K L]

def artinSet (m : Modulus K) (σ : Gal(L/K)) : Set (Ideal (𝓞 K)) :=
  {p | p.IsMaximal ∧ ∃ P : (Ideal (𝓞 K))⁰, P.val = p ∧
    FractionalIdeal.mk0 K P ∈ m.coprimeSubgroup ∧ full K L (FractionalIdeal.mk0 K P) = σ}

set_option maxHeartbeats 1800000 in
lemma artin_density (m : Modulus K) (h : m.IsArtinMapFor L (full K L))
    (σ : Gal(L/K)) : HasDirichletDensity K (artinSet m σ) (1 / (finrank K L : ℝ)) := by
  let X := m.artinCharacters L (full K L)
  let e : (Gal(L/K) →* ℂˣ) ≃* X := MulEquiv.ofBijective (m.dualArtin L _ h.1)
    (dualArtin_bijective m L _ h.1 (surj_coprime_of_artin m _ h))
  let d := (NFExist.complex_dual Gal(L/K)).some
  letI : Finite X := Finite.of_equiv _ (d.symm.trans e).toEquiv
  letI : Fintype X := Fintype.ofFinite X
  have hcard : Nat.card X = finrank K L :=
    (Nat.card_congr (e.symm.trans d).toEquiv).trans (IsGalois.card_aut_eq_finrank K L)
  obtain ⟨a,ha⟩ := full_surj m h.1.1 σ
  let C := RayClassGroup.mk m a
  have heq : artinSet m σ = shifted m X C := by
    ext p
    constructor
    · rintro ⟨hp,P,rfl,hP,hσ⟩
      refine ⟨hp,P,rfl,hP,fun χ => ?_⟩
      obtain ⟨ψ,rfl⟩ := e.surjective χ
      exact congrArg ψ (hσ.trans ha.symm)
    · rintro ⟨hp,P,rfl,hP,hχ⟩
      refine ⟨hp,P,rfl,hP,?_⟩
      letI : NeZero (Monoid.exponent Gal(L/K) : ℂ) :=
        ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
      apply (CommGroup.forall_apply_eq_apply_iff _ (M := ℂ)).mp
      intro ψ
      exact (show ψ (full K L (FractionalIdeal.mk0 K P)) = ψ (full K L a.val)
        from hχ (e ψ)).trans (congrArg ψ ha)
  rw [heq,← hcard]
  exact shifted_density m X C

end NumberField.NFChebotarev
