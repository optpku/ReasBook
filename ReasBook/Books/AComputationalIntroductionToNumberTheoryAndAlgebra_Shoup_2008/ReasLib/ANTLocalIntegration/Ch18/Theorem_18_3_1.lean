/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.Theorem_18_2_1
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
@[expose] public section
namespace ANTLocal.Ch18
namespace ProjectionNumerator

open Polynomial ReversedLaurentSeries
open scoped BigOperators

variable {F : Type*} [Field F]

private theorem embed_monomial (d : ℕ) (a : F) :
    polynomialToLaurentSeries (monomial d a) = HahnSeries.single (-(d : ℤ)) a := by
  change Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F)) (monomial d a) = _
  rw [Polynomial.aeval_monomial, HahnSeries.single_pow]
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

private theorem embed_coeff (p : F[X]) (i : ℕ) :
    (polynomialToLaurentSeries p).coeff (-(i : ℤ)) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, HahnSeries.coeff_add, coeff_add, hf, hg]
  | monomial d a =>
    rw [embed_monomial, HahnSeries.coeff_single, coeff_monomial]
    simp [eq_comm]

/-- A reversed sequence starts at exponent one, so if its product by φ
is a polynomial, the numerator has degree strictly smaller than φ. -/
theorem numerator_degree_lt (φ p : F[X]) (s : ℕ → F)
    (h : polynomialToLaurentSeries p = polynomialToLaurentSeries φ * reversedLaurentSeries s) :
    p ∈ degreeLT F φ.natDegree := by
  classical
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro k hk
  rw [← embed_coeff, h]
  have he : polynomialToLaurentSeries φ =
        ∑ j ∈ φ.support, HahnSeries.single (-(j : ℤ)) (φ.coeff j) := by
    calc
      _ = polynomialToLaurentSeries (∑ j ∈ φ.support, monomial j (φ.coeff j)) :=
        congrArg polynomialToLaurentSeries (Polynomial.sum_monomial_eq φ).symm
      _ = _ := by simp only [map_sum, embed_monomial]
  rw [he, Finset.sum_mul, HahnSeries.coeff_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hji : j ≤ k := (Polynomial.le_natDegree_of_mem_supp _ hj).trans hk
  rw [HahnSeries.coeff_single_mul, reversedLaurentSeries_coeff_nonpos _ _ (by omega), mul_zero]

private theorem series_smul_eq (c : F) (u : LaurentSeries F) :
    c • u = (algebraMap F (LaurentSeries F) c) * u := by
  apply HahnSeries.ext
  funext n
  rw [HahnSeries.coeff_smul, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, sub_zero, smul_eq_mul]

private noncomputable def seriesMap : (ℕ → F) →ₗ[F] LaurentSeries F where
  toFun := reversedLaurentSeries
  map_add' s t := by
    apply HahnSeries.ext
    funext n
    by_cases hn : n ≤ 0
    · simp only [HahnSeries.coeff_add, reversedLaurentSeries_coeff_nonpos _ _ hn, add_zero]
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 :=
        ⟨n.toNat - 1, by omega⟩
      rw [hk, HahnSeries.coeff_add]
      simp only [reversedLaurentSeries_coeff, Pi.add_apply]
  map_smul' c s := by
    apply HahnSeries.ext
    funext n
    by_cases hn : n ≤ 0
    · simp only [HahnSeries.coeff_smul, reversedLaurentSeries_coeff_nonpos _ _ hn, smul_zero]
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 :=
        ⟨n.toNat - 1, by omega⟩
      rw [hk, HahnSeries.coeff_smul]
      simp only [reversedLaurentSeries_coeff, Pi.smul_apply, RingHom.id_apply]

variable {V : Type*} [AddCommGroup V] [Module F V]

private noncomputable def projectSeq (s : ℕ → V) : Module.Dual F V →ₗ[F] (ℕ → F) where
  toFun π n := π (s n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem generates_projection (s : ℕ → V) (φ : F[X]) (h : generates φ s)
    (π : Module.Dual F V) : generates φ (projectSeq s π) := by
  intro n
  have hh := congrArg π (h n)
  simpa only [map_sum, map_smul, map_zero, projectSeq, LinearMap.coe_mk,
    AddHom.coe_mk] using hh

/-- Construct the source's numerator map σ, characterized concretely by
multiplying the reversed projected series by the generating polynomial. -/
theorem exists_numerator_map (s : ℕ → V) (φ : F[X]) (h : generates φ s) :
    ∃ σ : Module.Dual F V →ₗ[F] degreeLT F φ.natDegree,
      ∀ π : Module.Dual F V,
        polynomialToLaurentSeries ((σ π : degreeLT F φ.natDegree) : F[X]) =
          polynomialToLaurentSeries φ * reversedLaurentSeries (fun n => π (s n)) := by
  classical
  let z := (seriesMap (F := F)).comp (projectSeq s)
  have claim (π : Module.Dual F V) :
      ∃ p : F[X], polynomialToLaurentSeries p = polynomialToLaurentSeries φ * z π :=
    (generatingPolynomial_iff_mul_mem_range (projectSeq s π) φ).mp
      (generates_projection s φ h π)
  let numerator (π : Module.Dual F V) : degreeLT F φ.natDegree :=
    ⟨Classical.choose (claim π), numerator_degree_lt φ _ _ (Classical.choose_spec (claim π))⟩
  have hn (π : Module.Dual F V) : polynomialToLaurentSeries (numerator π : F[X]) =
      polynomialToLaurentSeries φ * z π := Classical.choose_spec (claim π)
  let σ : Module.Dual F V →ₗ[F] degreeLT F φ.natDegree :=
    { toFun := numerator
      map_add' π ρ := by
        apply Subtype.ext
        apply polynomialToLaurentSeries_injective
        change polynomialToLaurentSeries (numerator (π+ρ) : F[X]) =
          polynomialToLaurentSeries ((numerator π : F[X])+(numerator ρ : F[X]))
        simp only [map_add, hn, mul_add]
      map_smul' c π := by
        apply Subtype.ext
        apply polynomialToLaurentSeries_injective
        change polynomialToLaurentSeries (numerator (c • π) : F[X]) =
          polynomialToLaurentSeries (c • (numerator π : F[X]))
        have hc : polynomialToLaurentSeries (C c : F[X]) =
            algebraMap F (LaurentSeries F) c :=
          (polynomialToLaurentSeries (F := F)).commutes c
        have hz : z (c • π) = c • z π := map_smul z c π
        rw [hn, smul_eq_C_mul, map_mul, hc, hn, hz, series_smul_eq]
        ac_rfl }
  exact ⟨σ, hn⟩

/-- Independent initial vectors admit a linear family of dual functionals
realizing arbitrary initial projected values. -/
theorem exists_dual_initial_values {m : ℕ} (s : ℕ → V)
    (hfull : LinearIndependent F (fun i : Fin m => s i.val)) :
    ∃ lift : (Fin m → F) →ₗ[F] Module.Dual F V,
      ∀ (a : Fin m → F) (i : Fin m), lift a (s i.val) = a i := by
  classical
  let v := fun i : Fin m => s i.val
  let A := Finsupp.linearCombination F v
  have hker : A.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact linearIndependent_iff.mp hfull
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective hker
  let basis : Module.Basis (Fin m) F (Fin m →₀ F) := Finsupp.basisSingleOne
  let lift : (Fin m → F) →ₗ[F] Module.Dual F V := B.dualMap.comp (basis.constr F).toLinearMap
  refine ⟨lift, ?_⟩
  intro a i
  have he := DFunLike.congr_fun hB (basis i)
  have hs : B (s i.val) = basis i := by
    change B (A (basis i)) = basis i at he
    simpa [A, basis, v] using he
  change (B.dualMap ((basis.constr F) a)) (s i.val) = a i
  rw [LinearMap.dualMap_apply, hs, Module.Basis.constr_basis]

/-- For a full-rank initial segment and a nonzero φ, the source numerator
map is onto by comparing its injective restriction with the dimension m. -/
theorem numerator_map_surjective (s : ℕ → V) {φ : F[X]} (hφ : φ ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin φ.natDegree => s i.val))
    (σ : Module.Dual F V →ₗ[F] degreeLT F φ.natDegree)
    (hs : ∀ π : Module.Dual F V,
      polynomialToLaurentSeries ((σ π : degreeLT F φ.natDegree) : F[X]) =
      polynomialToLaurentSeries φ * reversedLaurentSeries (fun n => π (s n))) :
    Function.Surjective σ := by
  classical
  obtain ⟨lift,hlift⟩ := exists_dual_initial_values s hfull
  have hne : polynomialToLaurentSeries φ ≠ 0 :=
    (map_ne_zero_iff _ polynomialToLaurentSeries_injective).mpr hφ
  have hin : Function.Injective (σ.comp lift) := by
    intro a b e
    change σ (lift a) = σ (lift b) at e
    have hh := congrArg (fun q : degreeLT F φ.natDegree => polynomialToLaurentSeries (q : F[X])) e
    rw [hs,hs] at hh
    have hz := mul_left_cancel₀ hne hh
    funext i
    have hi := congrArg (fun q : LaurentSeries F => q.coeff ((i.val : ℤ)+1)) hz
    simpa only [reversedLaurentSeries_coeff, hlift] using hi
  let vecEquiv := degreeLTEquiv F φ.natDegree
  letI : FiniteDimensional F (degreeLT F φ.natDegree) := vecEquiv.symm.finiteDimensional
  let emp := LinearEquiv.ofInjectiveOfFinrankEq (σ.comp lift) hin vecEquiv.finrank_eq.symm
  intro p
  exact ⟨lift (emp.symm p), emp.apply_symm_apply p⟩

/-- For a monic nonzero denominator, RatFunc's reduced denominator is the
monic quotient by the normalized Euclidean greatest common divisor. -/
theorem monic_fraction_denom [DecidableEq F] (p φ : F[X]) (hφ : φ.Monic) :
    (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) φ).denom =
      φ /ₘ (EuclideanDomain.gcd p φ * C (EuclideanDomain.gcd p φ).leadingCoeff⁻¹) := by
  rename_i df
  cases (Subsingleton.elim (Classical.decEq F) df)
  classical
  let d := EuclideanDomain.gcd p φ
  have hdvd : d ∣ φ := EuclideanDomain.gcd_dvd_right _ _
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hφ.ne_zero hdvd
  have deg : d.degree ≤ φ.degree := Polynomial.degree_le_of_dvd hdvd hφ.ne_zero
  have hmon := monic_mul_leadingCoeff_inv hd
  let g := GCDMonoid.gcd p φ
  have hg : g = normalize d := gcd_eq_normalize
    (EuclideanDomain.dvd_gcd (gcd_dvd_left p φ) (gcd_dvd_right p φ))
    (dvd_gcd (EuclideanDomain.gcd_dvd_left p φ) (EuclideanDomain.gcd_dvd_right p φ))
  have deq : g = d * C d.leadingCoeff⁻¹ := by
    rw [hg,normalize_apply,Polynomial.coe_normUnit,CommGroupWithZero.coe_normUnit]
    exact leadingCoeff_ne_zero.mpr hd
  have gmon : g.Monic := deq ▸ hmon
  have ge : g.degree ≤ φ.degree := degree_le_of_dvd (gcd_dvd_right _ _) hφ.ne_zero
  have lcg : (φ / g).leadingCoeff=1 := by rw [leadingCoeff_div ge,hφ.leadingCoeff,gmon.leadingCoeff,div_one]
  rw [RatFunc.denom_div p hφ.ne_zero]
  change C (φ / g).leadingCoeff⁻¹ * (φ / g) = φ /ₘ (d * C d.leadingCoeff⁻¹)
  rw [← deq, Polynomial.divByMonic_eq_div _ gmon,lcg]
  simp

end ProjectionNumerator

open Polynomial ReversedLaurentSeries

/-- The projected sequence's monic minimal polynomial is the quotient
of the original polynomial by the gcd with its projected numerator. -/
theorem surjective_projection_formula {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (s : ℕ → V) (h : GeneratingPolynomial.checkedSequenceMinpoly (F := F) s ≠ 0)
    (hfull : LinearIndependent F (fun i : Fin (GeneratingPolynomial.checkedSequenceMinpoly (F := F) s).natDegree ↦ s i.val)) :
    ∃ sigma : Module.Dual F V →ₗ[F] Polynomial.degreeLT F (GeneratingPolynomial.checkedSequenceMinpoly (F := F) s).natDegree,
      Function.Surjective sigma ∧ ∀ pi : Module.Dual F V,
        GeneratingPolynomial.checkedSequenceMinpoly (F := F) (fun n ↦ pi (s n)) =
          (GeneratingPolynomial.checkedSequenceMinpoly (F := F) s) /ₘ
            (EuclideanDomain.gcd ((sigma pi : Polynomial.degreeLT F (GeneratingPolynomial.checkedSequenceMinpoly (F := F) s).natDegree) : F[X])
              (GeneratingPolynomial.checkedSequenceMinpoly (F := F) s) *
              C (EuclideanDomain.gcd
                ((sigma pi : Polynomial.degreeLT F (GeneratingPolynomial.checkedSequenceMinpoly (F := F) s).natDegree) : F[X])
                (GeneratingPolynomial.checkedSequenceMinpoly (F := F) s)).leadingCoeff⁻¹) := by
  classical
  let φ := GeneratingPolynomial.checkedSequenceMinpoly (F := F) s
  have φm : φ.Monic :=
    (GeneratingPolynomial.checkedSequenceMinpoly_monic_or_zero (F := F) s).resolve_right h
  have φgen : generates φ s :=
    (GeneratingPolynomial.isGeneratingPolynomialOfSequence_iff_mem_generatingPolynomials s φ).mpr
      ((GeneratingPolynomial.mem_generatingPolynomials_iff_dvd_minimalPoly s φ).mpr dvd_rfl)
  obtain ⟨sigma, hs⟩ := ProjectionNumerator.exists_numerator_map s φ φgen
  refine ⟨sigma, ProjectionNumerator.numerator_map_surjective s h hfull sigma hs, ?_⟩
  intro pi
  let numerator : F[X] := (sigma pi : F[X])
  let r : RatFunc F := algebraMap F[X] (RatFunc F) numerator / algebraMap F[X] (RatFunc F) φ
  let embed : F[X] →+* LaurentSeries F := polynomialToLaurentSeries.toRingHom
  have hinj : Function.Injective embed := polynomialToLaurentSeries_injective
  have hφn : embed φ ≠ 0 := (map_ne_zero_iff embed hinj).mpr h
  have hNZ : nonZeroDivisors F[X] ≤ (nonZeroDivisors (LaurentSeries F)).comap embed := by
    intro p hp
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff embed hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hp))
  have hr : ratFuncToLaurentSeries r = reversedLaurentSeries (fun i => pi (s i)) := by
    change embed r.num / embed r.denom = _
    rw [← RatFunc.liftRingHom_apply embed hNZ]
    unfold r
    rw [RatFunc.liftRingHom_apply_div]
    exact (div_eq_iff hφn).mpr ((hs pi).trans (mul_comm _ _))
  have hden := normalized_reduced_denominator_eq_minpoly (fun i => pi (s i)) r hr
  rw [r.monic_denom.leadingCoeff, inv_one, one_smul] at hden
  exact hden.trans (ProjectionNumerator.monic_fraction_denom numerator φ φm)

end ANTLocal.Ch18
