/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.Algebra.Polynomial.Div

/-!
# Exercise 16.17.24: rational roots of a monic integer polynomial are integers

Source (Shoup, Exercise 16.46): "Let `f ∈ ℤ[X]` be a monic polynomial. Show that if `f` has a
root `x ∈ ℚ`, then `x ∈ ℤ`, and `x` divides the constant term of `f`."

Translation bridges:

* `ℤ[X]` is `Polynomial ℤ`, and `f` is monic is `f.Monic`;
* "`f` has a root `x ∈ ℚ`" is `Polynomial.aeval x f = 0` (equivalently `f.IsRoot x`);
* "`x ∈ ℤ`" is rendered by exhibiting the integer witness `∃ m : ℤ, x = (m : ℚ)`, which is
  the same content as the canonical `Prop` predicate `IsLocalization.IsInteger ℤ x`
  (and, over `ℚ`, `Rat.isLocalizationIsInteger_iff : x ∈ Set.range Int.cast`);
* "`x` divides the constant term of `f`" is `m ∣ f.coeff 0` for that integer witness.

The general statement over a UFD `A` and its fraction field `K` is the existing canonical owner
`exists_integer_of_is_root_of_monic`; the `ℤ`/`ℚ` source statement is its
instantiation, checked below together with the companion API.
-/

@[expose] public section

open Polynomial

/- Exercise 16.17.24: for `f ∈ ℤ[X]` monic and a rational root `x` with `Polynomial.aeval x f = 0`,
there is `m : ℤ` with `x = (m : ℚ)` and `m ∣ f.coeff 0`; this is the `ℤ`/`ℚ` instance of the
canonical integral root theorem. -/
#check (fun (f : Polynomial ℤ) (hf : f.Monic) (x : ℚ) (hx : Polynomial.aeval x f = 0) =>
    (exists_integer_of_is_root_of_monic (A := ℤ) (K := ℚ) (p := f) hf (r := x) hx :
      ∃ m : ℤ, x = algebraMap ℤ ℚ m ∧ m ∣ f.coeff 0))

-- Companion forms: the first clause as `IsLocalization.IsInteger`, its `ℚ` characterization,
-- the numerator/denominator divisibility lemmas, and divisibility of the constant term by an
-- integer root.
#check (isInteger_of_is_root_of_monic (A := ℤ) (K := ℚ))
#check (Rat.isLocalizationIsInteger_iff)
#check (num_dvd_of_is_root (A := ℤ) (K := ℚ))
#check (den_dvd_of_is_root (A := ℤ) (K := ℚ))
#check (Polynomial.IsRoot.dvd_coeff_zero)
