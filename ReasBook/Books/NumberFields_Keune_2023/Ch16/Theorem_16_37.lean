/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Theorem_16_37_Product
public import NumberFields_Keune_2023.Ch16.Theorem_16_27
public import NumberFields_Keune_2023.Ch15.Lemma_15_21

/-! # Theorem 16.27 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

open scoped BigOperators NumberField IsMulCommutative

namespace NumberField.HilbertSymbolProduct

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

theorem prod_eq_one {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) (a b : Kˣ)
    (β : Lˣ) (hβ : (β : L) ^ n = algebraMap K L (b : K))
    (hgen : IntermediateField.adjoin K ({(β : L)} : Set L) = ⊤)
    (hExp : ∀ σ : Gal(L/K), σ ^ n = 1) (art : ArtinSymbolFamily K L) :
    let char := kummerChar hExp ⟨ζ, (mem_primitiveRoots hn).mpr hζ⟩ β
      ⟨(b : K), hβ.symm⟩
    let localFinite := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ↦
      char (art.localSymbol a v)
    (Function.mulSupport localFinite).Finite ∧
      (∏ w : InfinitePlace K, char (art.infiniteSymbol a w)) * (∏ᶠ v, localFinite v) = 1 := by
  intro χ f
  have hs := art.localSymbol_mulSupport_finite a
  constructor
  · apply hs.subset
    intro p hp h
    exact hp ((congrArg χ h).trans (map_one χ))
  · have h := congrArg χ (art.prod_eq_one a)
    rw [map_mul, map_prod, map_finprod χ hs, map_one] at h
    exact h

end NumberField.HilbertSymbolProduct
