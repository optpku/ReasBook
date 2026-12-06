/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_8_Stages
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exercise 15.3.7 (foundation): exponent vectors of the modified Stage 2

Shoup, §15.3, Exercise 15.3.7 modifies Stage 2 of Algorithm SEF. For `i = 1, …, k + 2` the
shifted relations (15.7) supply the exponent vector
`vᵢ = (eᵢ₁, …, eᵢₖ, 1) ∈ ℤ^{k+1}`, whose appended final coordinate records the shared shift
`δ`; the image `v̄ᵢ` of `vᵢ` lies in the `k + 1`-dimensional `ZMod 2`-space.

This file owns the exponent-vector layer: `sefShiftedExponentVector` (`vᵢ`),
`sefShiftedExponentImage` (`v̄ᵢ`), the linear-dependence predicate
`sefShiftedCoefficientDependence`, and the combined exponent
`sefShiftedDualExponent` of `∑ᵢ cᵢ vᵢ`, together with its coordinate companions.
-/

public section

namespace Ch15

/-- The Stage-2 exponent vector `v := (e₁, …, eₖ, 1)` of shifted relations: the first `k`
coordinates are the trial-division exponents `e`, and the last coordinate is `1`. -/
def sefShiftedExponentVector (k : ℕ) (e : Fin k → ℕ) : Fin (k + 1) → ℤ :=
  fun j ↦ if h : (j : ℕ) < k then (e ⟨j, h⟩ : ℤ) else 1

/-- Defining companion for `sefShiftedExponentVector`: the coordinate formula. -/
theorem sefShiftedExponentVector_apply (k : ℕ) (e : Fin k → ℕ) (j : Fin (k + 1)) :
    sefShiftedExponentVector k e j = if h : (j : ℕ) < k then (e ⟨j, h⟩ : ℤ) else 1 :=
  sorry

/-- The first `k` coordinates of `v = (e₁, …, eₖ, 1)` are the exponents `e`. -/
theorem sefShiftedExponentVector_of_lt (k : ℕ) (e : Fin k → ℕ) (j : Fin k) :
    sefShiftedExponentVector k e (Fin.castSucc j) = (e j : ℤ) :=
  sorry

/-- The appended final coordinate of `v = (e₁, …, eₖ, 1)` is `1`. -/
theorem sefShiftedExponentVector_last (k : ℕ) (e : Fin k → ℕ) :
    sefShiftedExponentVector k e (Fin.last k) = 1 :=
  sorry

/-- The image `v̄` of `v = (e₁, …, eₖ, 1)` in `(ZMod 2)^{k+1}`, i.e. `v` read modulo `2`. -/
def sefShiftedExponentImage (k : ℕ) (e : Fin k → ℕ) : Fin (k + 1) → ZMod 2 :=
  fun j ↦ (sefShiftedExponentVector k e j : ZMod 2)

/-- Defining companion for `sefShiftedExponentImage`: reduction of `v` modulo `2`. -/
theorem sefShiftedExponentImage_apply (k : ℕ) (e : Fin k → ℕ) (j : Fin (k + 1)) :
    sefShiftedExponentImage k e j = (sefShiftedExponentVector k e j : ZMod 2) :=
  sorry

/-- The first `k` coordinates of `v̄` are the exponents `eⱼ` modulo `2`. -/
theorem sefShiftedExponentImage_of_lt (k : ℕ) (e : Fin k → ℕ) (j : Fin k) :
    sefShiftedExponentImage k e (Fin.castSucc j) = (e j : ZMod 2) :=
  sorry

/-- The appended final coordinate of `v̄` is `1`. -/
theorem sefShiftedExponentImage_last (k : ℕ) (e : Fin k → ℕ) :
    sefShiftedExponentImage k e (Fin.last k) = 1 :=
  sorry

/-- A binary coefficient vector `c` is a linear dependence among the images `v̄ᵢ` of `e` when it is
nonzero and `∑ᵢ cᵢ v̄ᵢ = 0` in the `ZMod 2`-space `Fin (k + 1) → ZMod 2`. -/
def sefShiftedCoefficientDependence (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) : Prop :=
  c ≠ 0 ∧ ∑ i, c i • sefShiftedExponentImage k (e i) = 0

/-- Defining companion for `sefShiftedCoefficientDependence`. -/
theorem sefShiftedCoefficientDependence_iff (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) :
    sefShiftedCoefficientDependence k c e ↔
      c ≠ 0 ∧ ∑ i, c i • sefShiftedExponentImage k (e i) = 0 :=
  Iff.rfl

/-- The combined exponent `(e₁, …, eₖ₊₁) := c₁ v₁ + ⋯ + c_{k+2} v_{k+2}` of the dependence `c`:
in coordinate `j` it is `∑ᵢ cᵢ vᵢⱼ`. -/
def sefShiftedDualExponent (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) : Fin (k + 1) → ℤ :=
  fun j ↦ ∑ i, ((c i).val : ℤ) * sefShiftedExponentVector k (e i) j

/-- Defining companion for `sefShiftedDualExponent`: the coordinate formula. -/
theorem sefShiftedDualExponent_apply (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) (j : Fin (k + 1)) :
    sefShiftedDualExponent k c e j =
      ∑ i, ((c i).val : ℤ) * sefShiftedExponentVector k (e i) j :=
  sorry

/-- For `j < k` the combined exponent of `πⱼ` is `∑ᵢ cᵢ eᵢⱼ`. -/
theorem sefShiftedDualExponent_of_lt (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) (j : Fin k) :
    sefShiftedDualExponent k c e (Fin.castSucc j) =
      ∑ i, ((c i).val : ℤ) * (e i j : ℤ) :=
  sorry

/-- The final combined exponent, the coefficient `e_{k+1}` of `δ`, is `∑ᵢ cᵢ`. -/
theorem sefShiftedDualExponent_last (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) :
    sefShiftedDualExponent k c e (Fin.last k) = ∑ i, ((c i).val : ℤ) :=
  sorry

/-- The combined exponent is the `c`-weighted sum of the exponent vectors `vᵢ`; the parity of its
coordinates is equivalent to the vanishing of the image form in `(ZMod 2)^{k+1}`. -/
theorem sefShiftedDualExponent_even_iff (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) :
    (∀ j, 2 ∣ sefShiftedDualExponent k c e j) ↔
      ∑ i, c i • sefShiftedExponentImage k (e i) = 0 :=
  sorry

/-- The combined exponents `q := (e₁ / 2, …, eₖ / 2)` of the `πⱼ`, the halves of the first `k`
coordinates of `sefShiftedDualExponent`, used in the source's `β`. -/
def sefShiftedHalfExponent (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) : Fin k → ℤ :=
  fun j ↦ sefShiftedDualExponent k c e (Fin.castSucc j) / 2

/-- Defining companion for `sefShiftedHalfExponent`: each coordinate is half the combined exponent
of the corresponding prime. -/
theorem sefShiftedHalfExponent_apply (k : ℕ) (c : Fin (k + 2) → ZMod 2)
    (e : Fin (k + 2) → Fin k → ℕ) (j : Fin k) :
    sefShiftedHalfExponent k c e j =
      sefShiftedDualExponent k c e (Fin.castSucc j) / 2 :=
  sorry

/-- The source's `β := π₁^{e₁/2} ⋯ πₖ^{eₖ/2} δ^{-e_{k+1}/2}` for the combined exponents of the
k+2 shifted relations, built from the exponent layer. -/
noncomputable def sefShiftedHalfBeta {n : ℕ} (primes : List ℕ) (π : ℕ → (ZMod n)ˣ)
    (δ : (ZMod n)ˣ) (k : ℕ) (hk : k = primes.length)
    (c : Fin (k + 2) → ZMod 2) (e : Fin (k + 2) → Fin k → ℕ) : (ZMod n)ˣ :=
  sefShiftedBeta primes π δ
    (fun j ↦ sefShiftedHalfExponent k c e (Fin.cast hk.symm j))
    (-(sefShiftedDualExponent k c e (Fin.last k)) / 2)

/-- Defining companion for `sefShiftedHalfBeta`. -/
theorem sefShiftedHalfBeta_def {n : ℕ} (primes : List ℕ) (π : ℕ → (ZMod n)ˣ)
    (δ : (ZMod n)ˣ) (k : ℕ) (hk : k = primes.length)
    (c : Fin (k + 2) → ZMod 2) (e : Fin (k + 2) → Fin k → ℕ) :
    sefShiftedHalfBeta primes π δ k hk c e =
      sefShiftedBeta primes π δ
        (fun j ↦ sefShiftedHalfExponent k c e (Fin.cast hk.symm j))
        (-(sefShiftedDualExponent k c e (Fin.last k)) / 2) :=
  sorry

end Ch15

end
