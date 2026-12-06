/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_2_1

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_2_2_EeaMatrix

/-!
# Definition 4.2.2 (source §4.2): `Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]`

Source passage (Shoup, §4.2 "The extended Euclidean algorithm", printed p.80):

> "For `i = 1, …, λ`, we have `(rᵢ, rᵢ₊₁)ᵀ = !![0, 1; 1, -qᵢ] · (rᵢ₋₁, rᵢ)ᵀ`. Recursively expanding
> the right-hand side of this equation, we have
> `Mᵢ := !![0, 1; 1, -qᵢ] ⋯ !![0, 1; 1, -q₁]`.
> This defines the `2 × 2` matrix `Mᵢ` for `i = 1, …, λ`. If we additionally define `M₀` to be the
> `2 × 2` identity matrix, then it is easy to see that for `i = 0, …, λ`, we have
> `Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]`."

The pipeline label `Definition 4.2.2` points at the sentence defining `M₀` together with the
read-off `Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]`; the source prints this passage inside the §4.2 matrix
paragraph and not as a numbered heading, so the file records the source-faithful statement under
the label.

The source's index range is `i = 0, …, λ`. The source bundle and the project's reconstruction
owner do not introduce a length `λ`, so the statement is made for every `i : ℕ`; on the
terminating prefix of the table this is exactly the source range.

`Mᵢ` is stated as an arbitrary concrete matrix family `M : ℕ → Matrix (Fin 2) (Fin 2) ℤ` equipped
with the initial condition `M 0 = 1` and the recursion
`M (i+1) = !![0, 1; 1, -qᵢ₊₁] * M i` of `Mᵢ := !![0, 1; 1, -qᵢ] ⋯ !![0, 1; 1, -q₁]`, where
`qᵢ₊₁ = eeaQuotient (r i) (r (i+1))`; the index shift is the source shift in
`EeaMatrix.step` (`trans (q (i+1))`). The entry computation `Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]` is then
the induction form of the read-off, valid for any family satisfying the source's initial
condition and transition recursion together with the EEA recurrences for `r`, `s`, `t`.

The labeled entry is therefore the induction principle: any family satisfying the source's initial
condition and transition recursion is the coefficient table. The concrete table assertion is the
owner form `EeaMatrix.coefficientFamily_iff_product` together with the projection
`EeaMatrix.IsCoefficientFamily.entries_eq` (checked below): the owner's matrix family is the
concrete product `EeaMatrix.product` and the read-off is not assumed as a field. The source's
following read-off `det Mᵢ = sᵢ * tᵢ₊₁ - tᵢ * sᵢ₊₁` is recorded as the non-label companion
`EeaMatrix.det_matrixEntries`.

Statements only; the proof body is `:= sorry`.
-/

public section

namespace RationalReconstruction

variable {n b : ℕ}

/-- Definition 4.2.2: let `M₀` be the `2 × 2` identity matrix and, for `i = 1, …, λ`, let `Mᵢ` be
the product `!![0, 1; 1, -qᵢ] ⋯ !![0, 1; 1, -q₁]` of the EEA transition matrices, i.e. any family
satisfying the initial condition `M 0 = 1` and the transition recursion
`M (i + 1) = !![0, 1; 1, -qᵢ₊₁] * M i` with `qᵢ₊₁ = ⌊rᵢ / rᵢ₊₁⌋`. If the table columns satisfy
the EEA recurrences `rᵢ = qᵢ * rᵢ₊₁ + rᵢ₊₂`, `sᵢ = qᵢ * sᵢ₊₁ + sᵢ₊₂`, `tᵢ = qᵢ * tᵢ₊₁ + tᵢ₊₂`,
then for `i = 0, …, λ` (the source range; stated here for every `i : ℕ` since `λ` is not modelled)
one has `Mᵢ = !![sᵢ, tᵢ; sᵢ₊₁, tᵢ₊₁]`; this is the induction form of that read-off. -/
theorem matrixEntries_eq (S : ReconstructionState n b) (M : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : M 0 = 1)
    (hstep : ∀ i,
      M (i + 1) = EeaMatrix.transMat (eeaQuotient (S.r i) (S.r (i + 1))) * M i)
    (hq : ∀ i, eeaQuotient (S.r i) (S.r (i + 1)) * S.r (i + 1) + S.r (i + 2) = S.r i)
    (hs : ∀ i, eeaQuotient (S.r i) (S.r (i + 1)) * S.s (i + 1) + S.s (i + 2) = S.s i)
    (ht : ∀ i, eeaQuotient (S.r i) (S.r (i + 1)) * S.t (i + 1) + S.t (i + 2) = S.t i)
    (i : ℕ) : M i = !![S.s i, S.t i; S.s (i + 1), S.t (i + 1)] :=
  sorry

/-- The determinant read-off following Definition 4.2.2 in the source: for the matrix family of
`EeaMatrix S`, `det Mᵢ = sᵢ * tᵢ₊₁ - tᵢ * sᵢ₊₁`. It is the `Matrix.det_fin_two` form of the entry
formula from the source read-off for the concrete product `EeaMatrix.product (M.q)` of the owner. -/
theorem EeaMatrix.det_matrixEntries (M : EeaMatrix S) (i : ℕ) :
    (EeaMatrix.product M.q i).det = S.s i * S.t (i + 1) - S.t i * S.s (i + 1) :=
  sorry

end RationalReconstruction

-- Non-label anchors: the transition matrix of the recursive product `Mᵢ`, the concrete product,
-- and the complete coefficient-family predicate of the bundled owner.
open RationalReconstruction in
#check @EeaMatrix.transMat
open RationalReconstruction in
#check @EeaMatrix.transMat_apply
open RationalReconstruction in
#check @EeaMatrix.product
open RationalReconstruction in
#check @EeaMatrix.IsCoefficientFamily.entries_eq
open RationalReconstruction in
#check @Matrix.det_fin_two
open RationalReconstruction in
#check @eeaQuotient

end


namespace ANT.Ch4

/-- The matrix of the actual Euclidean trace consists of two consecutive
rows of Bézout coefficients. -/
public theorem euclid_matrix_rows (a b i : ℕ) (hab : b ≤ a) (hi : i ≤ ANTLocal.Euclid.divisions a b) :
    euclidMatrix a b i = !![ANTLocal.Euclid.s a b i, ANTLocal.Euclid.t a b i;
      ANTLocal.Euclid.s a b (i + 1), ANTLocal.Euclid.t a b (i + 1)] := by
  sorry

end ANT.Ch4
