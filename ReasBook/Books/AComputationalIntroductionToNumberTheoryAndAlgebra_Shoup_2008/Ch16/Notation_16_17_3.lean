/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_17_3_MonicNormalForm
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_17_3_FractionField
public import Mathlib.Data.Fin.Basic

/-!
# Notation 16.17.3: factorization in `D[X]` versus `F[X]`

Let `D` be a unique factorization domain with fraction field `F`. Write a nonzero `f : D[X]` as
`f = C u * C (∏ i, p i ^ a i) * ∏ j, q j ^ b j`, with `u` a unit, the `p i` non-associate
irreducibles of `D`, and the `q j` non-associate non-constant irreducibles of `D[X]`. Then over
`F = Frac D`, `f` factors as
`f.map (algebraMap D K) = C c * ∏ j, g j ^ b j`, where
`g j = monicNormalForm (q j.map (algebraMap D K))` is the monic associate of `q j` and
`c = algebraMap D K (u * ∏ i, p i ^ a i * ∏ j, lc(q j) ^ b j)`. The monic normal form is
`Polynomial.monicNormalForm`, defined concretely as `C p.leadingCoeff⁻¹ * p`.
-/

open Polynomial

/-- Supplied-factorization bridge for **Notation 16.17.3**: if
`f = C u * C (∏ i, p i ^ a i) * ∏ j, q j ^ b j` over `D` with `f ≠ 0`, then the fraction-field
image of `f` is the scalar `c = algebraMap D K (u * ∏ i, p i ^ a i * ∏ j, lc(q j) ^ b j)` times
the product of the powers `g j ^ b j`, where `g j = monicNormalForm (q j.map (algebraMap D K))`.
This is the scalar bookkeeping used by the source-labeled theorem below. -/
public theorem Polynomial.map_eq_C_mul_prod_monicNormalForm {D : Type u} {K : Type v}
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] [Field K] [Algebra D K]
    [IsFractionRing D K] {r s : ℕ} (u : D) (p : Fin r → D) (a : Fin r → ℕ)
    (q : Fin s → D[X]) (b : Fin s → ℕ) (f : D[X])
    (hfac : f = C u * C (∏ i, p i ^ a i) * ∏ j, q j ^ b j) (hf : f ≠ 0) :
    f.map (algebraMap D K) =
      C (algebraMap D K (u * (∏ i, p i ^ a i) * (∏ j, leadingCoeff (q j) ^ b j))) *
        ∏ j, (monicNormalForm ((q j).map (algebraMap D K))) ^ b j :=
  sorry

/-- **Notation 16.17.3** (1): let `D` be a unique factorization domain with fraction field `K`
and let `f ≠ 0` be written as `f = C u * C (∏ i, p i ^ a i) * ∏ j, q j ^ b j`, where `u` is a
unit, the `p i` are pairwise non-associate irreducibles of `D`, and the `q j` are pairwise
non-associate, irreducible, non-constant polynomials over `D`. Then in `K[X]`,
`f` factors as `C c * ∏ j, g j ^ b j` with
`c = algebraMap D K (u * ∏ i, p i ^ a i * ∏ j, lc(q j) ^ b j)` and
`g j = monicNormalForm (q j.map (algebraMap D K))` the monic associate of `q j` in `K[X]`. -/
public theorem Polynomial.map_eq_C_mul_prod_monicNormalForm_with_source_hypotheses
    {D : Type u} {K : Type v} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    [Field K] [Algebra D K] [IsFractionRing D K] {r s : ℕ} (u : D) (p : Fin r → D)
    (a : Fin r → ℕ) (q : Fin s → D[X]) (b : Fin s → ℕ) (f : D[X])
    (hfac : f = C u * C (∏ i, p i ^ a i) * ∏ j, q j ^ b j) (hf : f ≠ 0)
    (hu : IsUnit u) (hp : ∀ i, Irreducible (p i)) (hpa : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hq : ∀ j, Irreducible (q j)) (hqdeg : ∀ j, (q j).natDegree ≠ 0)
    (hqb : ∀ j k, j ≠ k → ¬ Associated (q j) (q k)) :
    f.map (algebraMap D K) =
      C (algebraMap D K (u * (∏ i, p i ^ a i) * (∏ j, leadingCoeff (q j) ^ b j))) *
        ∏ j, (monicNormalForm ((q j).map (algebraMap D K))) ^ b j :=
  sorry

/-- **Notation 16.17.3** (2): an irreducible non-constant polynomial `f_j` over the unique
factorization domain `D` is primitive. -/
public theorem Polynomial.source_isPrimitive_of_irreducible_of_natDegree_ne_zero {D : Type u}
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] {q : D[X]} (hq : Irreducible q)
    (hdeg : q.natDegree ≠ 0) : q.IsPrimitive :=
  isPrimitive_of_irreducible_of_natDegree_ne_zero hq hdeg

/-- **Notation 16.17.3** (3): the monic associate `g_j` in `K[X]` of a non-constant irreducible
`f_j` over `D` is irreducible. -/
public theorem Polynomial.irreducible_monicNormalForm_map_source {D : Type u} {K : Type v}
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] [Field K] [Algebra D K]
    [IsFractionRing D K] {q : D[X]} (hq : Irreducible q) (hdeg : q.natDegree ≠ 0) :
    Irreducible (monicNormalForm (q.map (algebraMap D K))) :=
  irreducible_monicNormalForm_map hq hdeg

/-- **Notation 16.17.3** (4): the monic associates `g_j` in `K[X]` of pairwise non-associate
primitive nonzero factor polynomials `f_j` over `D` are pairwise non-associate. -/
public theorem Polynomial.source_not_associated_monicNormalForm {D : Type u} {K : Type v}
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] [Field K] [Algebra D K]
    [IsFractionRing D K] {s : ℕ} (q : Fin s → D[X]) (hq0 : ∀ j, q j ≠ 0)
    (hprim : ∀ j, (q j).IsPrimitive) (hq : ∀ j k, j ≠ k → ¬ Associated (q j) (q k)) :
    ∀ j k, j ≠ k →
      ¬ Associated (monicNormalForm ((q j).map (algebraMap D K)))
        (monicNormalForm ((q k).map (algebraMap D K))) :=
  sorry

/-- Monicness companion for **Notation 16.17.3** (4): the monic associates of nonzero factor
polynomials over `D` are monic in `K[X]`. -/
public theorem Polynomial.monic_monicNormalForm_map_source {D : Type u} {K : Type v}
    [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]
    {s : ℕ} (q : Fin s → D[X]) (hq0 : ∀ j, q j ≠ 0) :
    ∀ j, Monic (monicNormalForm ((q j).map (algebraMap D K))) :=
  fun j ↦ monicNormalForm_map_monic (IsFractionRing.injective D K) (q j) (hq0 j)
