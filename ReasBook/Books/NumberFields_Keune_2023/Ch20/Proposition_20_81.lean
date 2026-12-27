/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_27_RayProduct
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

open scoped NumberField IsMulCommutative
open IsDedekindDomain
open NumberField.InfinitePlace

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L]

def localArtinSymbol {𝔭 : HeightOneSpectrum (𝓞 K)} (A : FiniteArtinSymbol K L 𝔭) (α : Kˣ) :
    Gal(L/K) :=
  A.toFun (Units.map (algebraMap K (𝔭.adicCompletion K)) α)

open scoped Classical in

def infiniteLocalArtinSymbol (frob : InfinitePlace K → Gal(L/K)) (α : Kˣ)
    (v : InfinitePlace K) : Gal(L/K) :=
  if hv : v.IsReal then
    if v.embedding_of_isReal hv (α : K) < 0 then frob v else 1
  else 1

/-- Unfolding of `localArtinSymbol`: the finite-prime symbol is the local Artin map evaluated on
the image of `α` in `K_𝔭^*`. -/
theorem localArtinSymbol_def {𝔭 : HeightOneSpectrum (𝓞 K)} (A : FiniteArtinSymbol K L 𝔭)
    (α : Kˣ) :
    localArtinSymbol A α = A.toFun (Units.map (algebraMap K (𝔭.adicCompletion K)) α) :=
  rfl

/-- The local Artin symbol at a finite prime is multiplicative in `α`, since `ϑ_𝔭^(L)` is a group
homomorphism. -/
theorem localArtinSymbol_mul {𝔭 : HeightOneSpectrum (𝓞 K)} (A : FiniteArtinSymbol K L 𝔭)
    (α β : Kˣ) :
    localArtinSymbol A (α * β) = localArtinSymbol A α * localArtinSymbol A β :=
  by unfold localArtinSymbol; rw [map_mul,map_mul]

open scoped Classical in
/-- Unfolding of `infiniteLocalArtinSymbol`: the infinite-place symbol is `1` at a complex place,
and at a real place `v` it is `frob v` exactly when `α` is negative at `v`. -/
theorem infiniteLocalArtinSymbol_def (frob : InfinitePlace K → Gal(L/K)) (α : Kˣ)
    (v : InfinitePlace K) :
    infiniteLocalArtinSymbol frob α v =
      (if hv : v.IsReal then
        (if v.embedding_of_isReal hv (α : K) < 0 then frob v else 1) else 1) :=
  rfl

/-- A complex infinite place contributes the trivial factor to the product formula: the local
Artin symbol at a complex place is `1`. -/
theorem infiniteLocalArtinSymbol_eq_one_of_isComplex (frob : InfinitePlace K → Gal(L/K))
    (α : Kˣ) {v : InfinitePlace K} (hv : v.IsComplex) :
    infiniteLocalArtinSymbol frob α v = 1 :=
  by simp only [infiniteLocalArtinSymbol, dif_neg (not_isReal_iff_isComplex.mpr hv)]

/-- The infinite-place symbol is multiplicative in `α`: the sign of a product is the sum modulo
two of the signs of the factors, and `frob v ^ 2 = 1`. -/
theorem infiniteLocalArtinSymbol_mul (frob : InfinitePlace K → Gal(L/K))
    (hfrob_sq : ∀ v : InfinitePlace K, frob v ^ 2 = 1) (α β : Kˣ) (v : InfinitePlace K) :
    infiniteLocalArtinSymbol frob (α * β) v =
      infiniteLocalArtinSymbol frob α v * infiniteLocalArtinSymbol frob β v :=
  by
    by_cases hr : v.IsReal
    · have hα : v.embedding_of_isReal hr (α:K) ≠ 0 := (map_ne_zero _).mpr α.ne_zero
      have hβ : v.embedding_of_isReal hr (β:K) ≠ 0 := (map_ne_zero _).mpr β.ne_zero
      simp only [infiniteLocalArtinSymbol,dif_pos hr,Units.val_mul,map_mul]
      rcases lt_or_gt_of_ne hα with ha|ha <;> rcases lt_or_gt_of_ne hβ with hb|hb
      · rw [if_neg (not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le),
          if_pos ha,if_pos hb,← sq,hfrob_sq]
      · rw [if_pos (mul_neg_of_neg_of_pos ha hb),if_pos ha,if_neg (not_lt.mpr hb.le),mul_one]
      · rw [if_pos (mul_neg_of_pos_of_neg ha hb),if_neg (not_lt.mpr ha.le),if_pos hb,one_mul]
      · simp [ha.not_gt,hb.not_gt,(mul_pos ha hb).not_gt]
    · simp [infiniteLocalArtinSymbol,hr]

theorem localArtinSymbol_mulSupport_finite
    (A : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L 𝔭) (α : Kˣ) :
    (Function.mulSupport fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ localArtinSymbol (A 𝔭) α).Finite :=
  by
    obtain ⟨m,s,_,_,_,hu,he⟩ := NFResidue.common_modulus L α
    exact s.finite_toSet.subset (NFResidue.support_bound s hu A α he)

theorem localArtinSymbol_prod_eq_one
    (A : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L 𝔭)
    (frob : InfinitePlace K → Gal(L/K))
    (hfrob : ∀ v : InfinitePlace K, frob v = 1 ↔ v.IsUnramifiedIn L)
    (hfrob_mem : ∀ v : InfinitePlace K,
      ∃ w : InfinitePlace L, comap w (algebraMap K L) = v ∧
        frob v ∈ MulAction.stabilizer Gal(L/K) w)
    (hfrob_sq : ∀ v : InfinitePlace K, frob v ^ 2 = 1) (α : Kˣ) :
    (∏ v : InfinitePlace K, infiniteLocalArtinSymbol frob α v) *
        (∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), localArtinSymbol (A 𝔭) α) = 1 :=
  NFResidue.product A frob hfrob hfrob_mem α

theorem localArtinSymbol_prod_eq_one_of_finset
    (A : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), FiniteArtinSymbol K L 𝔭)
    (frob : InfinitePlace K → Gal(L/K))
    (hfrob : ∀ v : InfinitePlace K, frob v = 1 ↔ v.IsUnramifiedIn L)
    (hfrob_mem : ∀ v : InfinitePlace K,
      ∃ w : InfinitePlace L, comap w (algebraMap K L) = v ∧
        frob v ∈ MulAction.stabilizer Gal(L/K) w)
    (hfrob_sq : ∀ v : InfinitePlace K, frob v ^ 2 = 1) (α : Kˣ)
    (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : (Function.mulSupport fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦ localArtinSymbol (A 𝔭) α) ⊆
      (s : Set (HeightOneSpectrum (𝓞 K)))) :
    (∏ v : InfinitePlace K, infiniteLocalArtinSymbol frob α v) *
        (∏ 𝔭 ∈ s, localArtinSymbol (A 𝔭) α) = 1 :=
  by
    have h := localArtinSymbol_prod_eq_one A frob hfrob hfrob_mem hfrob_sq α
    rwa [finprod_eq_prod_of_mulSupport_subset _ hs] at h

end NumberField
