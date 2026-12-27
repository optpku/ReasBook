/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Assumption_15_61_Cofactor
public import NumberFields_Keune_2023.Ch15.Proposition_15_74_LocalArtinMap
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances

@[expose] public section

open scoped NumberField
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

def finiteArtinDecomposition (p : HeightOneSpectrum (𝓞 K))
    (q : Ideal.primesOver p.asIdeal (𝓞 L)) : Subgroup (L ≃ₐ[K] L) :=
  MulAction.stabilizer (L ≃ₐ[K] L) q

def infiniteArtinDecomposition (w : InfinitePlace L) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | w.comap σ.toRingEquiv.toRingHom = w}
  one_mem' := rfl
  mul_mem' := by
    intro σ τ hσ hτ
    change (σ * τ)⁻¹ • w = w
    change σ⁻¹ • w = w at hσ
    change τ⁻¹ • w = w at hτ
    rw [mul_inv_rev,mul_smul,hσ,hτ]
  inv_mem' := by
    intro σ h
    change σ⁻¹ • w = w at h
    change σ⁻¹⁻¹ • w = w
    rw [inv_inv]
    exact (congrArg (fun v => σ • v) h).symm.trans (smul_inv_smul σ w)

theorem infiniteArtinDecomposition_eq_stabilizer (w : InfinitePlace L) :
    infiniteArtinDecomposition (K := K) w = MulAction.stabilizer Gal(L/K) w := by
  ext σ
  change σ⁻¹ ∈ MulAction.stabilizer Gal(L/K) w ↔ σ ∈ MulAction.stabilizer Gal(L/K) w
  exact inv_mem_iff

namespace Modulus

def PrimePowerCofactor.fullCofactor {n : Modulus K} {p : HeightOneSpectrum (𝓞 K)}
    (P : PrimePowerCofactor n p) : Modulus K :=
  { P.cofactorModulus with infinitePart := n.infinitePart }

def removeInfinitePlace (n : Modulus K) (v : InfinitePlace K) : Modulus K :=
  { n with infinitePart := n.infinitePart \ {v} }

end Modulus
end NumberField
