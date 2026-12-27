/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.NumberTheory.NumberField.FractionalIdeal

@[expose] public section

noncomputable section

universe u

open scoped NumberField nonZeroDivisors

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace FractionalIdeal

instance instIsLattice (I : FractionalIdeal (𝓞 K)⁰ K) [NeZero I] :
    Submodule.IsLattice ℚ ((I : Submodule (𝓞 K) K).restrictScalars ℤ) where
  fg := by
    apply Module.Finite.iff_fg.mp
    change Module.Finite ℤ I
    infer_instance
  span_eq_top := by
    let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 I (NeZero.ne I)
    let b := basisOfFractionalIdeal K J
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact (mem_span_basisOfFractionalIdeal (I := J)).mp (Submodule.subset_span ⟨j,rfl⟩)

end FractionalIdeal

/-- A quadratic lattice has an integral basis of two elements, each nonzero. -/
theorem exists_span_pair_ne_zero_of_isLattice (M : Submodule ℤ K) [Algebra.IsQuadraticExtension ℚ K]
    [Submodule.IsLattice ℚ M] :
    ∃ a b : K, M = Submodule.span ℤ ({a,b}:Set K) ∧ b ≠ 0 := by
  classical
  have hdim : Module.finrank ℤ M = 2 :=
    (Module.finrank_eq_of_rank_eq ((Submodule.IsLattice.rank' ℚ M).trans (Module.finrank_eq_rank ℚ K).symm)).trans
      (Algebra.IsQuadraticExtension.finrank_eq_two ℚ K)
  let b := Module.finBasisOfFinrankEq ℤ M hdim
  have hp : Set.range (M.subtype ∘ b) = ({(b 0:K),(b 1:K)} : Set K) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp
    · rintro (rfl|hx)
      · exact ⟨0,rfl⟩
      · obtain rfl : x=(b 1:K) := hx; exact ⟨1,rfl⟩
  refine ⟨b 0,b 1,?_,fun h ↦ b.ne_zero 1 (Subtype.ext h)⟩
  rw [←hp,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]

theorem isLattice_iff_exists_span_pair (M : Submodule ℤ K) [Algebra.IsQuadraticExtension ℚ K] :
    Submodule.IsLattice ℚ M ↔
      Submodule.span ℚ (M : Set K) = ⊤ ∧ ∃ γ₁ γ₂ : K, M = Submodule.span ℤ ({γ₁, γ₂} : Set K) := by
  constructor
  · intro h
    obtain ⟨a,b,hp,-⟩ := exists_span_pair_ne_zero_of_isLattice M
    exact ⟨h.span_eq_top,a,b,hp⟩
  · rintro ⟨hs,a,b,he⟩
    exact ⟨he ▸ Submodule.fg_span (Set.toFinite _),hs⟩

theorem fractionalIdeal_isLattice_span [Algebra.IsQuadraticExtension ℚ K]
    {I : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) :
    Submodule.IsLattice ℚ ((I : Submodule (𝓞 K) K).restrictScalars ℤ) ∧
      ∃ γ₁ γ₂ : K,
        (I : Submodule (𝓞 K) K).restrictScalars ℤ = Submodule.span ℤ ({γ₁, γ₂} : Set K) := by
  letI : NeZero I := ⟨hI⟩
  let M := (I : Submodule (𝓞 K) K).restrictScalars ℤ
  have h : Submodule.IsLattice ℚ M := inferInstance
  exact ⟨h, ((isLattice_iff_exists_span_pair M).mp h).2⟩

end NumberField

/- The lattice condition on a `ℤ`-submodule: finitely generated over `ℤ` and spanning the ambient
`ℚ`-vector space, which is precisely the source's "lattice of `ℚ(√m)`". -/

/- The bridge instance of this file: the underlying `ℤ`-submodule of a nonzero fractional ideal of
any number field is a lattice, so downstream items recover the lattice structure by instance
search from `[NeZero I]`. -/

/- The source's `+` in `ℤγ₁ + ℤγ₂` read pointwise: `z ∈ ℤγ₁ + ℤγ₂` exactly when
`z = aγ₁ + bγ₂` with `a b : ℤ`. -/

/- The source's `+` read as a supremum of submodules: `ℤγ₁ + ℤγ₂ = ℤ∙γ₁ ⊔ ℤ∙γ₂`. -/

/- Quadraticity of `K`: `finrank ℚ K = 2`, so a lattice in `K` is a rank-`2` `ℤ`-lattice, matching
the chapter's "lattices of `ℚ(√m)`". -/

/- The `ℤ`-rank of `𝓞 K` equals the `ℚ`-dimension of `K`, the input making the rank of a lattice
in `K` equal to `2` in the quadratic case. -/
