/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Definition_16_26_NormResidue
public import NumberFields_Keune_2023.Ch20.Proposition_20_81

/-! # Theorem 16.22 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain NumberField.InfinitePlace

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L]

structure ArtinSymbolFamily (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] where
  /-- The local Artin map `ϑ_𝔭^(L)` at each finite prime `𝔭` for the abelian extension `L : K`. -/
  finiteSymbol : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L 𝔭
  /-- The infinite Frobenius `frob v = ϑ_v^(L)(-1)` at each infinite place `v`. -/
  frob : InfinitePlace K → Gal(L/K)
  frob_eq_one_iff_unramified : ∀ v : InfinitePlace K, frob v = 1 ↔ v.IsUnramifiedIn L
  frob_mem_stabilizer : ∀ v : InfinitePlace K, ∃ w : InfinitePlace L,
    comap w (algebraMap K L) = v ∧ frob v ∈ MulAction.stabilizer Gal(L/K) w
  frob_sq_eq_one : ∀ v : InfinitePlace K, frob v ^ 2 = 1

/-- The canonical construction of the Artin data from the local Artin maps at the finite
primes and an infinite Frobenius. -/
def ArtinSymbolFamily.ofArtinMaps (A : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L 𝔭)
    (frob : InfinitePlace K → Gal(L/K))
    (hfix : ∀ v : InfinitePlace K, frob v = 1 ↔ v.IsUnramifiedIn L)
    (hmem : ∀ v : InfinitePlace K, ∃ w : InfinitePlace L,
      comap w (algebraMap K L) = v ∧ frob v ∈ MulAction.stabilizer Gal(L/K) w)
    (hsq : ∀ v : InfinitePlace K, frob v ^ 2 = 1) : ArtinSymbolFamily K L :=
  ⟨A, frob, hfix, hmem, hsq⟩

/-- The infinite Frobenius `frob v` of an Artin symbol family is trivial exactly at the infinite
places `v` that are unramified in `L`. -/
theorem ArtinSymbolFamily.hfrob (art : ArtinSymbolFamily K L) :
    ∀ v : InfinitePlace K, art.frob v = 1 ↔ v.IsUnramifiedIn L := art.frob_eq_one_iff_unramified

/-- The infinite Frobenius `frob v` lies in the decomposition group (the stabilizer in `Gal(L/K)`)
of an infinite place `w` of `L` above `v`, and `frob v` only depends on the choice of `v`. -/
theorem ArtinSymbolFamily.hfrob_mem (art : ArtinSymbolFamily K L) :
    ∀ v : InfinitePlace K, ∃ w : InfinitePlace L, comap w (algebraMap K L) = v ∧
      art.frob v ∈ MulAction.stabilizer Gal(L/K) w := art.frob_mem_stabilizer

/-- The infinite Frobenius of an Artin symbol family has order at most two. -/
theorem ArtinSymbolFamily.hfrob_sq (art : ArtinSymbolFamily K L) :
    ∀ v : InfinitePlace K, art.frob v ^ 2 = 1 := art.frob_sq_eq_one

/-- `ArtinSymbolFamily.localSymbol` evaluates the finite-prime Artin symbol
`(a, L : K / 𝔭) = ϑ_𝔭^(L)(a)`. -/
def ArtinSymbolFamily.localSymbol (art : ArtinSymbolFamily K L) (a : Kˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) : Gal(L/K) :=
  localArtinSymbol (art.finiteSymbol 𝔭) a

/-- `ArtinSymbolFamily.infiniteSymbol` evaluates the infinite-prime Artin symbol `ϑ_v^(L)(a)`. -/
def ArtinSymbolFamily.infiniteSymbol (art : ArtinSymbolFamily K L) (a : Kˣ)
    (v : InfinitePlace K) : Gal(L/K) :=
  infiniteLocalArtinSymbol art.frob a v

/-- Normal form of the finite-prime Artin symbol: it is the local Artin symbol of the finite part of
the Artin data. -/
theorem ArtinSymbolFamily.localSymbol_def (art : ArtinSymbolFamily K L) (a : Kˣ)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    art.localSymbol a 𝔭 = localArtinSymbol (art.finiteSymbol 𝔭) a :=
    rfl

/-- Normal form of the infinite-prime Artin symbol: it is the infinite local Artin symbol of the
infinite Frobenius. -/
theorem ArtinSymbolFamily.infiniteSymbol_def (art : ArtinSymbolFamily K L) (a : Kˣ)
    (v : InfinitePlace K) :
    art.infiniteSymbol a v = infiniteLocalArtinSymbol art.frob a v :=
    rfl

/-- All but finitely many finite-prime Artin symbols `art.localSymbol a 𝔭` are trivial. -/
theorem ArtinSymbolFamily.localSymbol_mulSupport_finite (art : ArtinSymbolFamily K L) (a : Kˣ) :
    (Function.mulSupport fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ art.localSymbol a 𝔭).Finite :=
    localArtinSymbol_mulSupport_finite art.finiteSymbol a

noncomputable def prodResidueSymbol (art : ArtinSymbolFamily K L)
    (𝔤 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), completionPrimesAbove K L 𝔭)
    [∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      Algebra (𝔭.adicCompletion K) ((𝔤 𝔭 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) : Gal(L/K) :=
  (∏ v : InfinitePlace K, art.infiniteSymbol a v) *
    ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), normResidueSymbol (art.finiteSymbol 𝔭) (𝔤 𝔭) a

/-- `prodResidueSymbol_def` unfolds the product over all primes into the product over the infinite
places times the finitary product over the finite primes. -/
theorem prodResidueSymbol_def (art : ArtinSymbolFamily K L)
    (𝔤 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), completionPrimesAbove K L 𝔭)
    [∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      Algebra (𝔭.adicCompletion K) ((𝔤 𝔭 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) :
    prodResidueSymbol art 𝔤 a =
      (∏ v : InfinitePlace K, art.infiniteSymbol a v) *
        ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), normResidueSymbol (art.finiteSymbol 𝔭) (𝔤 𝔭) a :=
    rfl

/-- The finite-prime product in `prodResidueSymbol` is well-defined: all but finitely many norm
residue symbols `normResidueSymbol (art.finiteSymbol 𝔭) (𝔤 𝔭) a` are trivial. -/
theorem prodResidueSymbol_mulSupport_finite (art : ArtinSymbolFamily K L)
    (𝔤 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), completionPrimesAbove K L 𝔭)
    [∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      Algebra (𝔭.adicCompletion K) ((𝔤 𝔭 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) :
    (Function.mulSupport fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      normResidueSymbol (art.finiteSymbol 𝔭) (𝔤 𝔭) a).Finite :=
    art.localSymbol_mulSupport_finite a

theorem normResidueSymbol_eq_localArtinSymbol
    {𝔭 : HeightOneSpectrum (𝓞 K)} (A : FiniteArtinSymbol K L 𝔭)
    (𝔮 : completionPrimesAbove K L 𝔭)
    [Algebra (𝔭.adicCompletion K) ((𝔮 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) :
    normResidueSymbol A 𝔮 a = localArtinSymbol A a :=
    rfl

/-- The product over all primes of the norm residue symbols is the product over all primes of the
local Artin symbols, in the vocabulary of `localArtinSymbol_prod_eq_one`. -/
theorem prodResidueSymbol_eq_localArtin (art : ArtinSymbolFamily K L)
    (𝔤 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), completionPrimesAbove K L 𝔭)
    [∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      Algebra (𝔭.adicCompletion K) ((𝔤 𝔭 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) :
    prodResidueSymbol art 𝔤 a =
      (∏ v : InfinitePlace K, art.infiniteSymbol a v) *
        ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), art.localSymbol a 𝔭 :=
    rfl

/-- The total product of norm residue symbols is `1`, so the finite-prime product is the inverse of
the infinite-place product. -/
theorem finprod_normResidueSymbol_eq_inv_prod (art : ArtinSymbolFamily K L)
    (𝔤 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), completionPrimesAbove K L 𝔭)
    [∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      Algebra (𝔭.adicCompletion K) ((𝔤 𝔭 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) :
    (∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), normResidueSymbol (art.finiteSymbol 𝔭) (𝔤 𝔭) a) =
      (∏ v : InfinitePlace K, art.infiniteSymbol a v)⁻¹ :=
    by
      exact eq_inv_of_mul_eq_one_right
        (localArtinSymbol_prod_eq_one art.finiteSymbol art.frob art.hfrob art.hfrob_mem art.hfrob_sq a)

theorem normResidueSymbol_prod_eq_one (art : ArtinSymbolFamily K L)
    (𝔤 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), completionPrimesAbove K L 𝔭)
    [∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      Algebra (𝔭.adicCompletion K) ((𝔤 𝔭 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) :
    prodResidueSymbol art 𝔤 a = 1 :=
    localArtinSymbol_prod_eq_one art.finiteSymbol art.frob art.hfrob art.hfrob_mem art.hfrob_sq a

/-- The product formula in expanded form: the archimedean product of the infinite-place symbols
times the finitary product of the norm residue symbols at the finite primes is `1`. -/
theorem normResidueSymbol_prod_eq_one_of_localArtin (art : ArtinSymbolFamily K L)
    (𝔤 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), completionPrimesAbove K L 𝔭)
    [∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      Algebra (𝔭.adicCompletion K) ((𝔤 𝔭 : HeightOneSpectrum (𝓞 L)).adicCompletion L)]
    (a : Kˣ) :
    (∏ v : InfinitePlace K, art.infiniteSymbol a v) *
        ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), normResidueSymbol (art.finiteSymbol 𝔭) (𝔤 𝔭) a = 1 :=
    normResidueSymbol_prod_eq_one art 𝔤 a

theorem artinSymbolFamily_nonempty : Nonempty (ArtinSymbolFamily K L) := by
  classical
  have h (v : InfinitePlace K) : ∃ σ : Gal(L/K), (σ = 1 ↔ v.IsUnramifiedIn L) ∧
      (∃ w : InfinitePlace L, comap w (algebraMap K L) = v ∧
        σ ∈ MulAction.stabilizer Gal(L/K) w) ∧ σ ^ 2 = 1 := by
    obtain ⟨w,rfl⟩ := comap_surjective (K := L) v
    rw [isUnramifiedIn_comap]
    by_cases hu : w.IsUnramified K
    · exact ⟨1,iff_of_true rfl hu,⟨w,rfl,Subgroup.one_mem _⟩,one_pow _⟩
    let H := MulAction.stabilizer Gal(L/K) w
    have he : Nat.card H = 2 := not_isUnramified_iff_card_stabilizer_eq_two.mp hu
    letI : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [he]; decide)
    obtain ⟨σ,hσ⟩ := exists_ne (1 : H)
    refine ⟨σ.val,iff_of_false (fun h => hσ (Subtype.ext h)) hu,⟨w,rfl,σ.property⟩,?_⟩
    have hp : σ ^ 2 = 1 := by rw [← he]; exact pow_card_eq_one'
    exact congrArg Subtype.val hp
  choose f hf hw hs using h
  exact ⟨⟨fun p => Classical.choice (finiteArtinSymbol_nonempty p),f,hf,hw,hs⟩⟩

/-- The product formula on the given global elements, without having
to choose upper primes or auxiliary completed-field structures. -/
theorem ArtinSymbolFamily.prod_eq_one (art : ArtinSymbolFamily K L) (a : Kˣ) :
    (∏ v : InfinitePlace K, art.infiniteSymbol a v) *
      (∏ᶠ p : HeightOneSpectrum (𝓞 K), art.localSymbol a p) = 1 :=
  localArtinSymbol_prod_eq_one art.finiteSymbol art.frob art.hfrob art.hfrob_mem art.hfrob_sq a

end NumberField

end
