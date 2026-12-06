/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Theorem 16.17.18: Eisenstein's criterion over the fraction field

Source (Shoup, Theorem 16.17.18, numbered Theorem 16.50 in the text): let `D` be a UFD with
field of fractions `F`, and let `f = cₙ Xⁿ + ⋯ + c₀ ∈ D[X]`. If there is an irreducible
`p ∈ D` with `p ∤ cₙ`, `p ∣ cᵢ` for every `i < n`, and `p² ∤ c₀`, then `f` is irreducible
over `F`.

Translation. The source-facing conclusion `Irreducible (f.map (algebraMap D F))` is reached
through mathlib's ideal-form criterion `Polynomial.irreducible_of_eisenstein_criterion` for
`P := Ideal.span {p}` together with the Gauss-lemma transport
`Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map`. No competing
Eisenstein owner is introduced.
-/

public section

open Polynomial

variable {D : Type u} {F : Type v}
variable [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
variable [Field F] [Algebra D F] [IsFractionRing D F]

namespace Polynomial

/-- Theorem 16.17.18 (Eisenstein's criterion): let `D` be a UFD with field of fractions `F`,
let `p ∈ D` be prime, and let `f = cₙ Xⁿ + ⋯ + c₀ ∈ D[X]` have positive degree with `p ∤ cₙ`,
`p ∣ cᵢ` for every `0 ≤ i < n`, and `p² ∤ c₀`. Then `f` is irreducible over `F`, that is,
`f.map (algebraMap D F)` is irreducible in `F[X]`.

In a UFD the source's irreducible `p` is equivalently a prime element, which makes
`Ideal.span {p}` a prime ideal and is the form consumed by the canonical criterion. The
hypothesis `f.IsPrimitive` is the Gauss-lemma content condition needed to transport
irreducibility from `D[X]` to the fraction field; the source's nonzero top coefficient alone
does not supply it for arbitrary content. Divisibility is expressed as
`c ∈ Ideal.span {p}`, and `p² ∤ c₀` as `f.coeff 0 ∉ Ideal.span {p} ^ 2`. -/
theorem irreducible_map_of_irreducible_of_eisenstein {f : Polynomial D} {p : D}
    (hp : Prime p) (hprim : f.IsPrimitive) (hdeg : 0 < f.degree)
    (hfl : f.leadingCoeff ∉ Ideal.span ({p} : Set D))
    (hlow : ∀ n : ℕ, n < f.degree → f.coeff n ∈ Ideal.span ({p} : Set D))
    (h0 : f.coeff 0 ∉ Ideal.span ({p} : Set D) ^ 2) :
    Irreducible (f.map (algebraMap D F)) :=
  by
    exact hprim.irreducible_iff_irreducible_map_fraction_map.mp
      (Polynomial.irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime hp)
        hfl hlow hdeg h0 hprim)


/-- Theorem 16.50 in its stated fraction-field form (PDF pp. 480–481).
Any content coprime to p can be removed without changing these conditions. -/
theorem irreducible_map_of_eisenstein_source {f : Polynomial D} {p : D}
    (hp : Irreducible p) (hdeg : 0 < f.degree) (hlc : ¬ p ∣ f.leadingCoeff)
    (hcoeff : ∀ n : ℕ, n < f.degree → p ∣ f.coeff n)
    (hzero : ¬ p ^ 2 ∣ f.coeff 0) :
    Irreducible (f.map (algebraMap D F)) := by
      letI : NormalizedGCDMonoid D := Classical.choice inferInstance
      have hp' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
      have hcoeff_eq (i : ℕ) : f.coeff i = f.content * f.primPart.coeff i := by
        simpa only [coeff_C_mul] using
          congrArg (fun q : Polynomial D ↦ q.coeff i) f.eq_C_content_mul_primPart
      have hleading : f.leadingCoeff = f.content * f.primPart.leadingCoeff := by
        simpa only [leadingCoeff_mul, leadingCoeff_C] using
          congrArg (fun q : Polynomial D ↦ q.leadingCoeff) f.eq_C_content_mul_primPart
      have hcop : ¬ p ∣ f.content := fun h ↦ hlc (hleading ▸ dvd_mul_of_dvd_left h _)
      have hdeg' : f.primPart.degree = f.degree := by
        have hf : f ≠ 0 := ne_zero_of_degree_gt hdeg
        rw [degree_eq_natDegree f.primPart_ne_zero, degree_eq_natDegree hf, f.natDegree_primPart]
      have hprim : Irreducible (f.primPart.map (algebraMap D F)) := by
        apply irreducible_map_of_irreducible_of_eisenstein hp' f.isPrimitive_primPart (hdeg' ▸ hdeg)
        · rw [Ideal.mem_span_singleton]
          exact fun h ↦ hlc (hleading ▸ dvd_mul_of_dvd_right h _)
        · intro n hn
          rw [Ideal.mem_span_singleton]
          exact (hp'.dvd_mul.mp ((hcoeff_eq n) ▸ hcoeff n (hdeg' ▸ hn))).resolve_left hcop
        · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact fun h ↦ hzero ((hcoeff_eq 0) ▸ dvd_mul_of_dvd_right h _)
      have hcu : IsUnit (C (algebraMap D F f.content)) := by
        apply isUnit_C.mpr
        apply isUnit_iff_ne_zero.mpr
        intro h
        have hc : f.content = 0 := (IsFractionRing.injective D F) (h.trans (map_zero _).symm)
        exact hcop (hc.symm ▸ dvd_zero p)
      have heq := congrArg (Polynomial.map (algebraMap D F)) f.eq_C_content_mul_primPart
      rw [heq, Polynomial.map_mul, Polynomial.map_C, irreducible_isUnit_mul hcu]
      exact hprim

end Polynomial

end
