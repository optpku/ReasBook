/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_37_Galois
public import Mathlib.RepresentationTheory.Rep.Basic

@[expose] public section

noncomputable section

universe u

namespace IsDedekindDomain

namespace HeightOneSpectrum

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

abbrev primesOver (𝔭 : HeightOneSpectrum R) (S : Type u) [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] : Type u :=
  {𝔮 : HeightOneSpectrum S // under R 𝔮 = 𝔭}

variable {S : Type u} [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S]

variable {G : Type u} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

noncomputable instance instMulActionPrimesOver (𝔭 : HeightOneSpectrum R) :
    MulAction G (primesOver 𝔭 S) where
  smul g 𝔮 :=
    ⟨g • 𝔮.1,
      (HeightOneSpectrum.ext
        (Ideal.under_smul (A := R) (P := (𝔮.1 : HeightOneSpectrum S).asIdeal) (g := g))).trans
        𝔮.2⟩
  one_smul 𝔮 := Subtype.ext (one_smul G 𝔮.1)
  mul_smul g h 𝔮 := Subtype.ext (mul_smul g h 𝔮.1)

noncomputable instance instDistribMulActionFinsuppPrimesOver (𝔭 : HeightOneSpectrum R) :
    DistribMulAction G (primesOver 𝔭 S →₀ ℤ) :=
  Finsupp.comapDistribMulAction

noncomputable def primesOverRep (𝔭 : HeightOneSpectrum R) (S : Type u) [CommRing S]
    [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S] (G : Type u) [Group G]
    [MulSemiringAction G S] [SMulCommClass G R S] : Rep ℤ G :=
  Rep.ofDistribMulAction ℤ G (primesOver 𝔭 S →₀ ℤ)

end HeightOneSpectrum

end IsDedekindDomain
