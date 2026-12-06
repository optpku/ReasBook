/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Proposition_16_7_1

open Polynomial

public section

/-- Equation (16.2), PDF p. 451. Divisibility is characterized by the inequalities
at every monic irreducible polynomial, with `⊤` for the zero polynomial. -/
theorem Polynomial.nu_dvd_iff {F : Type u} [Field F] (g h : Polynomial F) :
    h ∣ g ↔ ∀ p : Polynomial F, p.Monic → Irreducible p → nu p h ≤ nu p g := sorry

/-- Divisibility implies the pointwise multiplicity inequality: if `h ∣ g`, then for every monic
irreducible `p` we have `ν_p h ≤ ν_p g`. -/
theorem Polynomial.nu_le_nu_of_dvd {F : Type u} [Field F] (g h p : Polynomial F) (hp : p.Monic)
    (hirr : Irreducible p) (hdvd : h ∣ g) : nu p h ≤ nu p g := sorry

/-- The pointwise multiplicity inequality implies divisibility: if `ν_p h ≤ ν_p g` for every monic
irreducible `p`, then `h ∣ g`. -/
theorem Polynomial.nu_dvd_of_forall_nu_le {F : Type u} [Field F] (g h : Polynomial F)
    (hle : ∀ p : Polynomial F, p.Monic → Irreducible p → nu p h ≤ nu p g) : h ∣ g := sorry

end
