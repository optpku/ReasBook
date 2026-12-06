/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_28_IntegerGcd
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.GCDMonoid.Basic

/-! Shoup, Exercise 16.51 (PDF p. 482). The output restores the common
integer content to the primitive part of a denominator-cleared rational gcd.
Its nonzero representative has positive leading coefficient.
-/

public section

namespace Polynomial

/-- **Exercise 16.17.28** (printed as Exercise 16.51): given `g, h ∈ ℤ[X]` and a
greatest common divisor `d ∈ ℚ[X]` of their images, the explicit integer polynomial
`Polynomial.integerGcdOfRat g h d` (denominator clearing, primitive part, unit normalization) is a
greatest common divisor of `g` and `h` in `ℤ[X]`. The cost analysis of the source exercise is not
formalized. -/
theorem integerGcdOfRat_isGCD (g h : Polynomial ℤ) (d : Polynomial ℚ)
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d) :
    Ch16.IsGCD g h (Polynomial.integerGcdOfRat g h d) :=
  sorry

/-- `Polynomial.integerGcdOfRat g h d` divides `g` in `ℤ[X]`, provided `d` is a greatest common
divisor of the images of `g` and `h` in `ℚ[X]`. -/
theorem integerGcdOfRat_dvd_left (g h : Polynomial ℤ) (d : Polynomial ℚ)
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d) :
    Polynomial.integerGcdOfRat g h d ∣ g :=
  sorry

/-- `Polynomial.integerGcdOfRat g h d` divides `h` in `ℤ[X]`, provided `d` is a greatest common
divisor of the images of `g` and `h` in `ℚ[X]`. -/
theorem integerGcdOfRat_dvd_right (g h : Polynomial ℤ) (d : Polynomial ℚ)
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d) :
    Polynomial.integerGcdOfRat g h d ∣ h :=
  sorry

/-- Under the source input condition, an integer polynomial `e` divides the output exactly when it
divides both `g` and `h`: the universal greatest-divisor property of the computed answer. -/
theorem integerGcdOfRat_dvd_iff (g h : Polynomial ℤ) (d : Polynomial ℚ)
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d)
    (e : Polynomial ℤ) :
    e ∣ Polynomial.integerGcdOfRat g h d ↔ e ∣ g ∧ e ∣ h :=
  sorry

/-- A nonzero output has positive leading coefficient. It need not have unit
leading coefficient (for example, the gcd of 2X and 2X is 2X). -/
theorem integerGcdOfRat_leadingCoeff_pos (g h : Polynomial ℤ) (d : Polynomial ℚ)
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d)
    (hne : d ≠ 0) : 0 < (integerGcdOfRat g h d).leadingCoeff := sorry

/-- Associated rational gcd inputs give associated integer outputs. Their normalized forms agree. -/
theorem integerGcdOfRat_associated_of_isGCD {g h : Polynomial ℤ} {d d' : Polynomial ℚ}
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d)
    (hd' : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d')
    (hassoc : Associated d d') :
    Associated (Polynomial.integerGcdOfRat g h d) (Polynomial.integerGcdOfRat g h d') :=
  sorry

/-- Uniqueness of the normalized answer for polynomials: two greatest common divisors of `g` and
`h` in `ℤ[X]` with nonnegative leading coefficient coincide. -/
theorem eq_of_isGCD_of_leadingCoeff_nonneg {D D' g h : Polynomial ℤ}
    (hD : Ch16.IsGCD g h D) (hD' : Ch16.IsGCD g h D')
    (hD0 : 0 ≤ D.leadingCoeff) (hD'0 : 0 ≤ D'.leadingCoeff) : D = D' :=
  sorry

/-- The normalized output is unique among the outputs: rational gcd inputs of the images always
give the same integer answer. -/
theorem integerGcdOfRat_congr_inputs (g h : Polynomial ℤ) {d d' : Polynomial ℚ}
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d)
    (hd' : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d') :
    Polynomial.integerGcdOfRat g h d = Polynomial.integerGcdOfRat g h d' :=
  sorry

/-- When `d ≠ 0`, the output is nonzero and its image in `ℚ[X]` is associated to `d`. -/
theorem integerGcdOfRat_map_associated (g h : Polynomial ℤ) (d : Polynomial ℚ) (hd : d ≠ 0)
    (hinput : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d) :
    (Polynomial.integerGcdOfRat g h d).map (Int.castRingHom ℚ) ≠ 0 ∧
      Associated ((Polynomial.integerGcdOfRat g h d).map (Int.castRingHom ℚ)) d :=
  sorry

/-- A greatest common divisor with nonnegative leading coefficient equals
the normalized output. -/
theorem integerGcdOfRat_eq_of_isGCD_of_leadingCoeff_nonneg
    (g h : Polynomial ℤ) (d : Polynomial ℚ) (D : Polynomial ℤ)
    (hd : Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) d)
    (hD : Ch16.IsGCD g h D) (hD0 : 0 ≤ D.leadingCoeff) :
    Polynomial.integerGcdOfRat g h d = D := sorry

/-- Bridge to the canonical normalized gcd: when `d` is the canonical `ℚ[X]` gcd of the images of
`g` and `h` and `d ≠ 0`, the output is the canonical `ℤ[X]` gcd of `g` and `h`. -/
theorem integerGcdOfRat_eq_gcd (g h : Polynomial ℤ) (d : Polynomial ℚ)
    (hne : d ≠ 0)
    (hd : d = gcd (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ))) :
    integerGcdOfRat g h d = gcd g h :=
  sorry


/-- Dense coefficients in increasing degree order. -/
noncomputable def intGcdCoefficients (f : Polynomial ℤ) : List ℤ :=
  List.ofFn (fun i : Fin (f.natDegree + 1) ↦ f.coeff i.val)

noncomputable def intGcdInput (g h : Polynomial ℤ) (d : Polynomial ℚ) : List ℤ :=
  (g.natDegree : ℤ) :: (h.natDegree : ℤ) :: (d.natDegree : ℤ) ::
    (intGcdCoefficients g ++ intGcdCoefficients h ++
      (List.ofFn (fun i : Fin (d.natDegree + 1) ↦ d.coeff i.val)).flatMap
        (fun a ↦ [a.num, (a.den : ℤ)]))

/-- The denominator product has bit length bounded by the sum of the input
denominator bit lengths. Gcds of integer coefficients and exact division
then give a uniform polynomial-time integer RAM implementation. -/
theorem integerGcdOfRat_efficient :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d : ℕ, 0 < C ∧
      ∀ (g h : Polynomial ℤ) (q : Polynomial ℚ),
        Ch16.IsGCD (g.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ)) q →
        let input := intGcdInput g h q
        let size := (ANTLocal.IntRAM.serialize input).length
        ANTLocal.IntRAM.ComputesWithin program input (intGcdCoefficients (integerGcdOfRat g h q))
          ((C : ℝ) * ((size + 1 : ℕ) : ℝ) ^ d) C d := sorry

end Polynomial
