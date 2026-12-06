/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.RingTheory.Polynomial.Eisenstein

/-!
# Remark 16.17.4: Eisenstein's criterion over a UFD

Source (Shoup, Remark 16.17.4). The remark introduces Theorem 16.50 (Eisenstein's criterion):
let `D` be a UFD with field of fractions `F`, and let `f = cₙ Xⁿ + ⋯ + c₀ ∈ D[X]`. If there is an
irreducible `p ∈ D` with `p ∤ cₙ`, `p ∣ cᵢ` for `i < n`, and `p² ∤ c₀`, then `f` is irreducible
over `F`. The reusable statement is owned by
`Polynomial.irreducible_map_of_eisenstein` in `ReasLib.RingTheory.Polynomial.Eisenstein`.
-/

public section

universe u v

open Polynomial

/- Remark 16.17.4: Eisenstein's criterion (Shoup Theorem 16.50): for a UFD `D` with fraction
field `F`, a prime `p ∈ D`, and `f ∈ D[X]` primitive of positive degree with `p` not dividing the
leading coefficient, `p` dividing every coefficient of positive index below the degree, and
`p ^ 2` not dividing the constant coefficient, the image `f.map (algebraMap D F)` is irreducible
in `F[X]`. -/
#check (Polynomial.irreducible_map_of_eisenstein :
  ∀ {D : Type u} {F : Type v} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field F] [Algebra D F] [IsFractionRing D F] {f : Polynomial D} {p : D},
    Prime p → f.IsPrimitive → 0 < f.degree →
    f.leadingCoeff ∉ Ideal.span ({p} : Set D) →
    (∀ n : ℕ, n < f.degree → f.coeff n ∈ Ideal.span ({p} : Set D)) →
    f.coeff 0 ∉ Ideal.span ({p} : Set D) ^ 2 →
    Irreducible (f.map (algebraMap D F)))

end
