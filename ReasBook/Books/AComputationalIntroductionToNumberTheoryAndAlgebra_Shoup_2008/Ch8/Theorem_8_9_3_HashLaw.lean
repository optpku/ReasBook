/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceLeftoverHash
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ENNReal.Real

/-!
# The law of the leftover-hash pair `(H, Φ_H(X))`

The reusable owner behind the left-hand side of the book's leftover hash lemma (Theorem 8.37,
item `Theorem 8.9.3`): for a hash family `Φ : R → S → T`, a source law `p : PMF S`, a key type `R`
and a target type `T`, the probability mass function

* `PMF.leftoverHashLaw Φ p` on `R × T`, the law of `(H, Φ_H(X))` when `H` is uniform over `R` and
  `X` has law `p`, independent of `H`, with point mass
  `|R|⁻¹ * ∑_{s : Φ h s = t} p s`.

It is the joint-pair analogue of the marginal owners `PMF.hashedLaw` and `PMF.hashTripleLaw`: the
pair law is constructed concretely with `PMF.ofFintype`, with the shared normalization of `AntStatements.Ch8.independentHashLaw`. The first marginal `leftoverHashLaw_fst` is the uniform key law, so the construction
realizes the source's independence of `H` from `X` together with `H` uniform. Later leftover-hash
consumers (e.g. the middle-hash lemma, Theorem 8.38) import this module directly instead of the
full statement file.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe uR uS uT

namespace ProbabilityTheory

namespace PMF

variable {R : Type uR} {S : Type uS} {T : Type uT}

/-- `PMF.leftoverHashLaw Φ p` is the law of the pair `(H, Φ_H(X))` on `R × T`, where `H` is uniform
over the finite key set `R` and `X : PMF S` has law `p`, independent of `H`. Its point mass at
`(h, t)` is `|R|⁻¹ * ∑_{s : Φ h s = t} p s`, the uniform key mass times the `p`-mass of the fiber of
the hash `Φ h` through `t`. This is the concrete data owner of the pair whose distance from uniform
on `R × T` is the leftover hash lemma's `δ'`. -/
noncomputable def leftoverHashLaw [Fintype R] [Nonempty R] [Fintype S] [Fintype T] [DecidableEq T]
    (Φ : R → S → T) (p : PMF S) : PMF (R × T) :=
  AntStatements.Ch8.independentHashLaw Φ p

theorem leftoverHashLaw_eq_independentHashLaw [Fintype R] [Nonempty R] [Fintype S]
    [Fintype T] [DecidableEq T] (Φ : R → S → T) (p : PMF S) :
    leftoverHashLaw Φ p = AntStatements.Ch8.independentHashLaw Φ p := by
  unfold leftoverHashLaw
  rfl

/-- Point-mass formula for `PMF.leftoverHashLaw`: the mass of `(h, t)` is `|R|⁻¹` times the
`p`-mass of the fiber `{s : Φ h s = t}`. -/
theorem leftoverHashLaw_apply [Fintype R] [Nonempty R] [Fintype S] [Fintype T] [DecidableEq T]
    (Φ : R → S → T) (p : PMF S) (q : R × T) :
    leftoverHashLaw Φ p q =
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ s : S, if Φ q.1 s = q.2 then p s else 0 :=
  by
    rw [leftoverHashLaw_eq_independentHashLaw, AntStatements.Ch8.independentHashLaw,
      PMF.ofFintype_apply]

/-- The first marginal of `PMF.leftoverHashLaw` is the uniform key law on `R`: the construction
carries `H` uniformly distributed over `R`, independently of the source law `p`. -/
theorem leftoverHashLaw_fst [Fintype R] [Fintype S] [Fintype T] [DecidableEq T] [Nonempty R]
    (Φ : R → S → T) (p : PMF S) :
    (leftoverHashLaw Φ p).map Prod.fst = PMF.uniformOfFintype R :=
  by
    classical
    ext r
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, PMF.uniformOfFintype_apply]
    have hsum (a : R) : (∑ b : T, if r = a then leftoverHashLaw Φ p (a,b) else 0) =
        if r = a then (Fintype.card R : ℝ≥0∞)⁻¹ else 0 := by
      by_cases h : r = a
      · simp only [h, if_true, leftoverHashLaw_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hp := p.tsum_coe
        rw [tsum_fintype] at hp
        rw [hp, mul_one]
      · simp [h]
    simp only [hsum, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end PMF

end ProbabilityTheory
