/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_78
public import NumberFields_Keune_2023.Ch20.Notation_20_57_CompletionProduct

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L]

/-- The embedding `K^* ⟶ K_𝔭^*` of the global units of `K` into the units of the `𝔭`-adic
completion, induced by `K ⊆ K_𝔭`. It is the first arrow of the composition defining the norm
residue symbol at `𝔭`. -/
def globalUnitsToLocal (𝔭 : HeightOneSpectrum (𝓞 K)) : Kˣ →* (𝔭.adicCompletion K)ˣ :=
  Units.map (algebraMap K (𝔭.adicCompletion K))

/-- The embedding `K^* ⟶ K_𝔭^*` is the unit-level map induced by `algebraMap K K_𝔭`. -/
theorem globalUnitsToLocal_apply (𝔭 : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    globalUnitsToLocal 𝔭 a = Units.map (algebraMap K (𝔭.adicCompletion K)) a :=
  rfl

variable [FiniteDimensional K L] [IsAbelianGalois K L]

def normResidueSymbol (A : FiniteArtinSymbol K L 𝔭) (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)] :
    Kˣ →* Gal(L/K) :=
  A.toFun.comp (globalUnitsToLocal 𝔭)

/-- The norm residue symbol at `a ∈ K^*` is the local Artin map evaluated at the image of `a` in
`K_𝔭^*`: `(a, L : K / 𝔭) = ϑ_𝔭^(L)(a)`. -/
theorem normResidueSymbol_apply (A : FiniteArtinSymbol K L 𝔭) (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)] (a : Kˣ) :
    normResidueSymbol A 𝔮 a =
      A.toFun (Units.map (algebraMap K (𝔭.adicCompletion K)) a) :=
  rfl

/-- The norm residue symbol does not depend on the chosen prime `𝔮` above `𝔭`; only its local
norm criterion does. -/
theorem normResidueSymbol_eq_of_prime (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 𝔮' : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    [Algebra (𝔭.adicCompletion K) ((𝔮' : HeightOneSpectrum (𝓞 L)).adicCompletion L)] :
    normResidueSymbol A 𝔮 = normResidueSymbol A 𝔮' :=
  rfl

theorem normResidueSymbol_eq_one_iff_mem_localNormSubgroup (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    [ContinuousSMul (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)] (a : Kˣ) :
    normResidueSymbol A 𝔮 a = 1 ↔ globalUnitsToLocal 𝔭 a ∈ localNormSubgroup 𝔭 𝔮 :=
  by
    letI : 𝔮.val.asIdeal.LiesOver 𝔭.asIdeal := 𝔮.property.2
    change globalUnitsToLocal 𝔭 a ∈ A.toFun.ker ↔ _
    rw [ker_of_isFiniteArtinAt (𝔮 := 𝔮.val) A.toFun A.isArtin]
    rfl

end NumberField
