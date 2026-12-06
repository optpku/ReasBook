/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Remark 19.3.1

Let `E` be an extension of degree `ℓ` over a field `F`, and let `K` be an intermediate
field of `E` over `F`. Then the tower law gives
`Module.finrank F E = Module.finrank K E * Module.finrank F K`, so when `E` is finite over
`F` the degree `Module.finrank F K` divides `ℓ`; the divisibility needs a positive (finite)
degree of `E` over `F`, since `Module.finrank` reports `0` for infinite-dimensional
extensions.
-/

public section

universe u v

namespace Module

/-- Tower law for an intermediate field `K` of `E` over `F`, in the source factor order:
`(E : F) = (E : K) (K : F)` as natural-number finranks. -/
public theorem towerFinrank {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) :
    Module.finrank F E = Module.finrank K E * Module.finrank F K :=
  sorry

/-- If `E` has positive degree over `F`, then every intermediate field `K` of `E` over `F`
has degree over `F` dividing that degree. The positivity condition excludes the `0` sentinel
used by `Module.finrank` for infinite-dimensional extensions. -/
public theorem finrank_dvd_of_tower {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] (K : IntermediateField F E) (hpos : 0 < Module.finrank F E) :
    Module.finrank F K ∣ Module.finrank F E :=
  sorry

end Module

namespace Ch19.Remark_19_3_1

/-- Remark 19.3.1 (1): for a finite extension `E` of positive degree `ℓ` over `F` and an
intermediate field `K`, the tower law gives `ℓ = (E : K) (K : F)`. The hypothesis `0 < ℓ`
records that `ℓ` is a genuine (finite, nonzero) degree: `Module.finrank` reports `0` for
infinite-dimensional extensions. -/
public theorem remark_19_3_1_degree {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (K : IntermediateField F E) {ℓ : ℕ}
    (hℓ : Module.finrank F E = ℓ) (hℓ_pos : 0 < ℓ) :
    ℓ = Module.finrank K E * Module.finrank F K :=
  sorry

/-- Remark 19.3.1 (2): for a finite extension `E` of positive degree `ℓ` over `F`, the
degree of every intermediate field `K` over `F` divides `ℓ`. The hypotheses `[FiniteDimensional
F E]` and `0 < ℓ` make precise the source's hypothesis that `ℓ` is the positive finite
degree of `E` over `F`, since `Module.finrank` reports `0` for infinite-dimensional
extensions. -/
public theorem remark_19_3_1_dvd {F : Type u} {E : Type v} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (K : IntermediateField F E) {ℓ : ℕ}
    (hℓ : Module.finrank F E = ℓ) (hℓ_pos : 0 < ℓ) : Module.finrank F K ∣ ℓ :=
  sorry

end Ch19.Remark_19_3_1

end
