/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.ZMod
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.RingTheory.Ideal.Maps
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Example_7_2_17_CoprimeDenominators

/-!
# Reduction of `ℚ⁽ᵐ⁾` modulo `m`

For `m : ℕ`, the source (Shoup, Exercise 7.66) defines
`ρ : ℚ⁽ᵐ⁾ → ℤₘ` by `ρ(a / b) = [a]ₘ * ([b]ₘ)⁻¹` for `b` relatively prime to `m`. Here the carrier
is the existing `Ch7.coprimeDenSubalgebra m` (Example 7.26). The map `ρ` is
`coprimeDenToZMod m`, the ring homomorphism induced on the localization by
`Int.castRingHom (ZMod m)` through `IsLocalization.lift`; the localization instance is the global
named instance `Ch7.coprimeDenSubalgebra.instIsLocalization`.

The source's three questions are answered by `coprimeDenToZMod_algebraMap` and
`coprimeDenToZMod_apply_mk'` (the computation rule, hence unambiguous definition),
`coprimeDenToZMod_surjective`, and `coprimeDenToZMod_ker_eq_map_span` /
`coprimeDenToZMod_mem_ker_iff` / `coprimeDenToZMod_mem_ker_iff_num` (the kernel is the image of the
principal ideal `(m)`, and on fractions is described by `m ∣ a`).
-/

@[expose] public section

namespace Ch7

/-- The global named localization instance for `coprimeDenSubalgebra m`: it is the localization of
`ℤ` at the powers of `m`, exposed so that `IsLocalization.lift` and `IsLocalization.mk'` are
available on the carrier without local instance switching. -/
instance coprimeDenSubalgebra.instIsLocalization (m : ℕ) :
    IsLocalization (Submonoid.powers (m : ℤ)) (coprimeDenSubalgebra m) :=
  inferInstanceAs (IsLocalization (Submonoid.powers (m : ℤ))
    (Localization.subalgebra ℚ (Submonoid.powers (m : ℤ)) (powers_mem_nonZeroDivisors m)))

/-- Every element of the localization submonoid `powers (m : ℤ)` casts to a unit of `ZMod m`;
this is the admissibility hypothesis for `IsLocalization.lift` with `Int.castRingHom (ZMod m)`. -/
theorem isUnit_cast_of_mem_powers (m : ℕ) (y : Submonoid.powers (m : ℤ)) :
    IsUnit ((y : ℤ) : ZMod m) :=
  sorry

/-- The map `ρ : ℚ⁽ᵐ⁾ → ℤₘ` of Shoup Exercise 7.66, induced on `coprimeDenSubalgebra m` by the
reduction `ℤ → ℤₘ` via `IsLocalization.lift`. It sends `a / b` to `[a]ₘ * ([b]ₘ)⁻¹`
(`coprimeDenToZMod_apply_mk'`). -/
noncomputable def coprimeDenToZMod (m : ℕ) : coprimeDenSubalgebra m →+* ZMod m :=
  IsLocalization.lift (g := Int.castRingHom (ZMod m)) (hg := isUnit_cast_of_mem_powers m)

/-- The value of `ρ` on an integral element of `ℚ⁽ᵐ⁾`: `n` maps to its residue class `[n]ₘ`. -/
theorem coprimeDenToZMod_algebraMap (m : ℕ) (n : ℤ) :
    coprimeDenToZMod m (algebraMap ℤ (coprimeDenSubalgebra m) n) = (n : ZMod m) :=
  sorry

/-- The computation rule for `ρ` on a fraction `a / s` with denominator `s` a power of `m`:
`ρ(a / s) = [a]ₘ * ([s]ₘ)⁻¹`. -/
theorem coprimeDenToZMod_apply_mk' (m : ℕ) (a : ℤ) (s : Submonoid.powers (m : ℤ)) :
    coprimeDenToZMod m (IsLocalization.mk' (coprimeDenSubalgebra m) a s) =
      (a : ZMod m) * (((s : ℤ) : ZMod m))⁻¹ :=
  sorry

/-- `ρ` is surjective: every residue class modulo `m` is attained on the integral elements of
`ℚ⁽ᵐ⁾`. -/
theorem coprimeDenToZMod_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (coprimeDenToZMod m) :=
  sorry

/-- The kernel of `ρ` is the image in `ℚ⁽ᵐ⁾` of the principal ideal `(m) ⊆ ℤ`. -/
theorem coprimeDenToZMod_ker_eq_map_span (m : ℕ) (hm : 0 < m) :
    RingHom.ker (coprimeDenToZMod m) =
      Ideal.map (algebraMap ℤ (coprimeDenSubalgebra m)) (Ideal.span ({(m : ℤ)} : Set ℤ)) :=
  sorry

/-- On a source fraction `a / b` with `b` relatively prime to `m`, the element lies in `ker ρ`
exactly when `m ∣ a`. -/
theorem coprimeDenToZMod_mem_ker_iff (m : ℕ) (hm : 0 < m) (a b : ℤ) (hb : b ≠ 0)
    (hb' : Int.gcd b (m : ℤ) = 1)
    (h : (a : ℚ) / (b : ℚ) ∈ coprimeDenSubalgebra m) :
    (⟨(a : ℚ) / (b : ℚ), h⟩ : coprimeDenSubalgebra m) ∈ RingHom.ker (coprimeDenToZMod m) ↔
      (m : ℤ) ∣ a :=
  sorry

/-- The kernel on the canonical reduced fraction form: an element of `ℚ⁽ᵐ⁾` lies in `ker ρ` exactly
when its reduced numerator is divisible by `m`. -/
theorem coprimeDenToZMod_mem_ker_iff_num (m : ℕ) (hm : 0 < m) (x : coprimeDenSubalgebra m) :
    x ∈ RingHom.ker (coprimeDenToZMod m) ↔
      (m : ℤ) ∣ IsFractionRing.num ℤ (x : ℚ) :=
  sorry

end Ch7

end
