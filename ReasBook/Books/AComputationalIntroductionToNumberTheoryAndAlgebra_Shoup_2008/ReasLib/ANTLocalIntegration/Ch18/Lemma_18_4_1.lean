/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_6_4_Cyclic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_5

/-!
# Lemma 18.4.1 (Shoup, §18.4, bijective case): `c₀ ≠ 0`

Setup (source §18.4, equations (18.5)–(18.6)). Let `V` be a finite-dimensional vector space
over a field `F` and let `τ ∈ L_F(V)` be bijective. Put `β := δ ≠ 0` and form the linearly
generated sequence `Ψ i = τ^i δ` (18.5); let `φ = ∑_{j≤m} c_j X^j` (`c_m = 1`, `m > 0`) be
its minimal polynomial, so that (18.6) reads
`c₀ δ + c₁ τ(δ) + ⋯ + c_m τ^m(δ) = 0`.

The claim is `c₀ ≠ 0`: if `c₀ = 0`, applying `τ⁻¹` to (18.6) shows that `φ / X` is a
generating polynomial for `Ψ` of smaller degree, contradicting minimality of `φ`.

Formalization. The minimal polynomial of the sequence `τ^i δ` is the project owner
`AnnihilatingPolynomial.minimalPolyUnder τ δ` (the monic generator, or `0`, of the
annihilating ideal `annIdealUnder τ δ`), so `c₀` is `(minimalPolyUnder τ δ).coeff 0`. The
existence hypothesis `hex` (a non-zero annihilator of `δ`) makes `φ` non-zero, and
`minimalPolyUnder_least_degree` supplies its degree minimality. The proof below uses divisibility by the generator of the
annihilating ideal.
-/

public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v}
  [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- **Lemma 18.4.1** (Shoup, §18.4, bijective case). Let `τ : Module.End F V` be a bijective
endomorphism of a finite-dimensional `F`-vector space, `δ ≠ 0`, and let
`φ = minimalPolyUnder τ δ = ∑_{j≤m} c_j X^j` be the minimal polynomial of the sequence
`τ^i δ` (18.5), which is non-zero as soon as `δ` has a non-zero annihilating polynomial
`g` (`(aeval τ g) • δ = 0`). Then `c₀ = φ.coeff 0 ≠ 0`. -/
theorem minimalPolyUnder_coeff_zero_ne_zero_of_bijective (τ : Module.End F V) (δ : V)
    (hδ : δ ≠ 0) (hbij : Function.Bijective τ)
    (hex : ∃ g : Polynomial F, g ≠ 0 ∧ (aeval τ g : Module.End F V) • δ = 0) :
    (minimalPolyUnder τ δ : Polynomial F).coeff 0 ≠ 0 :=
  by
    intro hc
    let I := annIdealUnder (F := F) τ δ
    let g : F[X] := Submodule.IsPrincipal.generator I
    let phi : F[X] := minimalPolyUnder τ δ
    have generator_dvd {p : F[X]} (hp : p ∈ I) : g ∣ p :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hp
    have hg : g ≠ 0 := by
      obtain ⟨a, hane, ha⟩ := hex
      exact ne_zero_of_dvd_ne_zero hane (generator_dvd ((mem_annIdealUnder τ δ a).mpr ha))
    have hinv : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg)
    have hphi_form : phi = g * C g.leadingCoeff⁻¹ := minimalPolyUnder_eq_generator_mul τ δ
    have hphi : phi ≠ 0 := by rw [hphi_form]; exact mul_ne_zero hg (C_ne_zero.mpr hinv)
    have hmember : phi ∈ I := by
      rw [hphi_form, mul_comm]
      exact I.mul_mem_left _ (Submodule.IsPrincipal.generator_mem I)
    have hdegree : phi.natDegree = g.natDegree := by
      rw [hphi_form, natDegree_mul hg (C_ne_zero.mpr hinv), natDegree_C, Nat.add_zero]
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hc
    change phi = X * q at hq
    have hqne : q ≠ 0 := ne_zero_of_dvd_ne_zero hphi (hq ▸ dvd_mul_left q X)
    have happly : (aeval τ phi : Module.End F V) • δ = 0 := (mem_annIdealUnder τ δ phi).mp hmember
    rw [hq, map_mul, aeval_X, mul_smul] at happly
    have hzero : (aeval τ q : Module.End F V) • δ = 0 := by
      apply hbij.1
      simpa only [map_zero, Module.End.smul_def] using happly
    have hle := natDegree_le_of_dvd (generator_dvd ((mem_annIdealUnder τ δ q).mpr hzero)) hqne
    rw [hq, natDegree_mul X_ne_zero hqne, natDegree_X] at hdegree
    omega

/-- Source bridge for Lemma 18.4.1: under bijectivity, the source's generating polynomial
`φ / X` obtained from `φ = minimalPolyUnder τ δ` when `c₀ = 0` is the source's contradiction
candidate. This records the criterion `φ.coeff 0 ≠ 0` as `¬ (X : Polynomial F) ∣ φ`. -/
theorem not_X_dvd_minimalPolyUnder_of_bijective (τ : Module.End F V) (δ : V)
    (hδ : δ ≠ 0) (hbij : Function.Bijective τ)
    (hex : ∃ g : Polynomial F, g ≠ 0 ∧ (aeval τ g : Module.End F V) • δ = 0) :
    ¬ (X : Polynomial F) ∣ (minimalPolyUnder τ δ : Polynomial F) :=
  fun h ↦ minimalPolyUnder_coeff_zero_ne_zero_of_bijective τ δ hδ hbij hex
    (Polynomial.X_dvd_iff.mp h)

end AnnihilatingPolynomial

end
