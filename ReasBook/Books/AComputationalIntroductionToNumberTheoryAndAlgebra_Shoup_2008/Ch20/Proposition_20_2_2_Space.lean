/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Space used by storing a constant number of extension elements

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.2,
`Proposition 20.2.2`): a reasonably careful implementation of the `q`-th powering algorithm
stores only a constant number of elements of the extension `E` of `F`. Since each element of
`E` is represented by `[E : F]` coordinates in `F`, such an implementation needs space for
`O(ℓ)` elements of `F` whenever `[E : F] ≤ ℓ`.

`elemSpace c dim` is the concrete `F`-coordinate count for `c` elements of an `F`-extension of
dimension `dim`; `elemSpace_isBigO` is the associate `O(ℓ)` statement. The results are
`ℝ`-valued because they feed the asymptotic (`IsBigO`) interface.
-/

universe u

public section

open Filter Asymptotics

namespace MinpolyFrobenius

/-- The space model of Proposition 20.2.2: storing `c` elements of `E` of `F`-dimension `dim`,
each contributing `dim` coordinates, uses `c · dim` elements of `F`. -/
noncomputable def elemSpace (c dim : ℕ) : ℝ :=
  (c * dim : ℝ)

/-- The defining formula of `elemSpace`: `c` stored `E`-elements occupy `c · dim`
coordinates in `F`. -/
theorem elemSpace_def (c dim : ℕ) : elemSpace c dim = (c * dim : ℝ) :=
  sorry

/-- `c` stored `E`-elements occupy `c · [E : F]` elements of `F`. -/
theorem elemSpace_finrank (F : Type u) (E : Type u) [Field F] [Field E] [Algebra F E]
    (c : ℕ) : elemSpace c (Module.finrank F E) = (c * Module.finrank F E : ℝ) :=
  sorry

/-- A constant number `c` of `E`-elements occupies space for `O(ℓ)` elements of `F`, uniformly
in `ℓ ≥ [E : F]`. The asymptotic variable `ell` is the bound itself: for every `ell` with
`[E : F] ≤ ell`, the constant family `fun _ ↦ elemSpace c [E : F]` is `O(ell)`. -/
theorem elemSpace_isBigO (F : Type u) (E : Type u) [Field F] [Field E] [Algebra F E]
    (c : ℕ) :
    ∀ ell : ℕ, Module.finrank F E ≤ ell →
      (fun _ : ℕ ↦ elemSpace c (Module.finrank F E)) =O[atTop]
        (fun ell : ℕ ↦ (ell : ℝ)) :=
  sorry

end MinpolyFrobenius

end
