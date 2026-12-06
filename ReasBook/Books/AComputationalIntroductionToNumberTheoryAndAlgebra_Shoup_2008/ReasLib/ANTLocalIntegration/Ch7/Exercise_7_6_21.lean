/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_6_21_CoprimeDenReduction

/-!
# Exercise 7.6.21 (Shoup, Exercise 7.66): reduction of `ℚ⁽ᵐ⁾` modulo `m`

For `m : ℕ`, `ℚ⁽ᵐ⁾ = coprimeDenSubalgebra m` is the subring of `ℚ` of rationals `a / b` with `b`
relatively prime to `m` (Example 7.26). The map `ρ : ℚ⁽ᵐ⁾ → ℤₘ` is the ring homomorphism
`coprimeDenToZMod m`, defined by `IsLocalization.lift` and computed by
`ρ(a / b) = [a]ₘ * ([b]ₘ)⁻¹`. The declarations below restate the source's questions: the value
formula, the unambiguous definition, surjectivity, and the description of the kernel.
-/

@[expose] public section

namespace Ch7

/-! Canonical counterparts of the source formula: `coprimeDenToZMod` is `ρ`, its computation rule
on `IsLocalization.mk'` gives the `[a]ₘ * ([s]ₘ)⁻¹` value for a denominator `s` in
`Submonoid.powers (m : ℤ)`, and the kernel is described by the reduced numerator. -/
#check @coprimeDenToZMod
#check @coprimeDenToZMod_apply_mk'
#check @coprimeDenToZMod_mem_ker_iff_num

/-- Exercise 7.6.21: the value formula `ρ(a / b) = [a]ₘ * ([b]ₘ)⁻¹` for a rational `a / b` with
`b` nonzero and relatively prime to `m`. -/
theorem exercise_7_6_21_value (m : ℕ) (hm : 0 < m) (a b : ℤ) (hb : b ≠ 0)
    (hb' : Int.gcd b (m : ℤ) = 1)
    (h : (a : ℚ) / (b : ℚ) ∈ coprimeDenSubalgebra m) :
    coprimeDenToZMod m ⟨(a : ℚ) / (b : ℚ), h⟩ =
      (a : ZMod m) * ((b : ZMod m))⁻¹ :=
  sorry

/-- Exercise 7.6.21: `ρ` is unambiguously defined; two representations `a / b` and `c / d` of the
same rational, with `b, d` relatively prime to `m`, give the same residue. -/
theorem exercise_7_6_21_wellDefined (m : ℕ) (hm : 0 < m) {a b c d : ℤ} (hb : b ≠ 0)
    (hd : d ≠ 0) (hb' : Int.gcd b (m : ℤ) = 1) (hd' : Int.gcd d (m : ℤ) = 1)
    (hq : (a : ℚ) / (b : ℚ) = (c : ℚ) / (d : ℚ)) :
    (a : ZMod m) * ((b : ZMod m))⁻¹ = (c : ZMod m) * ((d : ZMod m))⁻¹ :=
  sorry

/-- Exercise 7.6.21: `ρ : ℚ⁽ᵐ⁾ → ℤₘ` is surjective. -/
theorem exercise_7_6_21_surjective (m : ℕ) (hm : 0 < m) :
    Function.Surjective (coprimeDenToZMod m) :=
  sorry

/-- Exercise 7.6.21: the kernel of `ρ` is the image in `ℚ⁽ᵐ⁾` of the principal ideal
`(m) ⊆ ℤ`. -/
theorem exercise_7_6_21_ker_eq_map_span (m : ℕ) (hm : 0 < m) :
    RingHom.ker (coprimeDenToZMod m) =
      Ideal.map (algebraMap ℤ (coprimeDenSubalgebra m)) (Ideal.span ({(m : ℤ)} : Set ℤ)) :=
  sorry

/-- Exercise 7.6.21: the kernel on fractions; a fraction `a / b` with `b` relatively prime to `m`
lies in `ker ρ` exactly when `m ∣ a`. -/
theorem exercise_7_6_21_mem_ker_iff (m : ℕ) (hm : 0 < m) (a b : ℤ) (hb : b ≠ 0)
    (hb' : Int.gcd b (m : ℤ) = 1)
    (h : (a : ℚ) / (b : ℚ) ∈ coprimeDenSubalgebra m) :
    (⟨(a : ℚ) / (b : ℚ), h⟩ : coprimeDenSubalgebra m) ∈ RingHom.ker (coprimeDenToZMod m) ↔
      (m : ℤ) ∣ a :=
  sorry

end Ch7

end
