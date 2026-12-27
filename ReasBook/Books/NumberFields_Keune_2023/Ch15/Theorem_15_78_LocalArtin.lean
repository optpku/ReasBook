/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77_Range
public import NumberFields_Keune_2023.Ch15.Proposition_15_74_LocalArtinMap
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import NumberFields_Keune_2023.Ch15.Theorem_15_78_Norm

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L] {𝔭 : HeightOneSpectrum (𝓞 K)}

noncomputable def localArtinDecompositionSubgroup (𝔭 : HeightOneSpectrum (𝓞 K))
    (𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) : Subgroup Gal(L/K) :=
  MulAction.stabilizer Gal(L/K) 𝔮

omit [NumberField L] [IsAbelianGalois K L] in
/-- Membership in the local decomposition group: `σ ∈ Z_𝔭^(L)` if and only if `σ` fixes the prime
`𝔮` over `𝔭`. -/
lemma localArtinDecompositionSubgroup_mem
    {𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)} {σ : Gal(L/K)} :
    σ ∈ localArtinDecompositionSubgroup 𝔭 𝔮 ↔ σ • 𝔮 = 𝔮 :=
  Iff.rfl

structure FiniteArtinSymbol (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] (p : HeightOneSpectrum (𝓞 K)) where
  toFun : (p.adicCompletion K)ˣ →* Gal(L/K)
  isArtin : Modulus.IsFiniteArtinAt p toFun

theorem finiteArtinSymbol_nonempty (p : HeightOneSpectrum (𝓞 K)) :
    Nonempty (FiniteArtinSymbol K L p) := by
  obtain ⟨θ,h⟩ := NFIndex.exists_symbol L p
  exact ⟨⟨θ,h⟩⟩

/-- The local Artin map `ϑ_𝔭^(L)` of the abelian extension `L : K` is valued in the decomposition
group `Z_𝔭^(L)`: its range is contained in the subgroup of `Gal(L/K)` fixing `𝔮`. -/
theorem LocalArtinMap.range_le_localArtinDecompositionSubgroup (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) :
    A.toFun.range ≤ localArtinDecompositionSubgroup 𝔭 𝔮 :=
  by
    let q : HeightOneSpectrum (𝓞 L) :=
      ⟨𝔮.val,𝔮.property.1,Ideal.ne_bot_of_mem_primesOver 𝔭.ne_bot 𝔮.property⟩
    letI : q.asIdeal.LiesOver 𝔭.asIdeal := 𝔮.property.2
    exact le_of_eq ((NFIndex.symbol_range 𝔭 q A.toFun A.isArtin).trans
      (Modulus.finiteArtinDecomposition_eq_stabilizer 𝔭 𝔮).symm)

/-- The local Artin map `ϑ_𝔭^(L)` of the abelian extension `L : K`, valued in the decomposition
group `Z_𝔭^(L)`: the global local Artin map restricted to the subgroup of `Gal(L/K)` fixing `𝔮`. -/
noncomputable def LocalArtinMap.toDecompositionSubgroup (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) :
    (𝔭.adicCompletion K)ˣ →* localArtinDecompositionSubgroup 𝔭 𝔮 :=
  A.toFun.codRestrict _ fun x ↦
    LocalArtinMap.range_le_localArtinDecompositionSubgroup A 𝔮 (MonoidHom.mem_range.mpr ⟨x, rfl⟩)

/-- The decomposition-group-valued local Artin map belongs to the decomposition group of `𝔮`. -/
theorem LocalArtinMap.toDecompositionSubgroup_apply_mem (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) (a : (𝔭.adicCompletion K)ˣ) :
    ((LocalArtinMap.toDecompositionSubgroup A 𝔮 a : localArtinDecompositionSubgroup 𝔭 𝔮) : Gal(L/K)) ∈
      localArtinDecompositionSubgroup 𝔭 𝔮 :=
  (LocalArtinMap.toDecompositionSubgroup A 𝔮 a).property

noncomputable def localArtinMap (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) :
    (𝔭.adicCompletion K)ˣ →* localArtinDecompositionSubgroup 𝔭 𝔮 :=
  LocalArtinMap.toDecompositionSubgroup A 𝔮

/-- The decomposition-group-valued local Artin map is the global local Artin map followed by the
inclusion of `Z_𝔭^(L)` in `Gal(L/K)`. -/
theorem localArtinMap_apply (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) (a : (𝔭.adicCompletion K)ˣ) :
    ((localArtinMap A 𝔮 a : localArtinDecompositionSubgroup 𝔭 𝔮) : Gal(L/K)) = A.toFun a :=
  rfl

/-- The kernel of the decomposition-group-valued local Artin map equals the kernel of the global
local Artin map: passing to the subgroup `Z_𝔭^(L)` does not change the kernel. -/
theorem ker_localArtinMap_eq_ker (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : Ideal.primesOver 𝔭.asIdeal (𝓞 L)) :
    MonoidHom.ker (localArtinMap A 𝔮) = MonoidHom.ker A.toFun :=
  by
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

end NumberField
