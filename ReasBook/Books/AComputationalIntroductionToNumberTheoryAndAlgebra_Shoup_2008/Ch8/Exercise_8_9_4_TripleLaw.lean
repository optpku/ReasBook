/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ENNReal.Real

/-!
# The leftover-hash triple laws

The reusable owners behind the left-hand side of the book's Exercise 8.71 (Exercise 8.9.4): for a
hash family `Φ : R → S → T`, a joint law `q : PMF (S × V)` of a pair `(X, Z)`, a key type `R`, and a
target type `T`, the two probability mass functions on `R × T × V`

* `PMF.hashTripleLaw Φ q`, the law of `(H, Φ_H(X), Z)` when `H` is uniform over `R` and `(X, Z)` has
  law `q`, independent of `H`, with point mass
  `|R|⁻¹ * ∑_{s : Φ h s = t} q (s, u)`;
* `PMF.uniformTripleLaw q`, the law of `(H, Y, Z)` when `H` is uniform over `R`, `Y` is uniform over
  `T`, and `Z` has the marginal law `q.map Prod.snd`, independent of `H` and `Y`, with point mass
  `|R|⁻¹ * |T|⁻¹ * P[Z = u]`.

Both are honest `PMF`-valued data constructed concretely from `q` and `Φ` via `PMF.ofFintype`: only
the normalization proofs are deferred. Partitioning the joint law `q` over the fibers
`{s : Φ h s = t}` realizes the source's independence of `H` from `(X, Z)` together with the uniform
key, and the marginal `q.map Prod.snd` realizes the fact that `Z` alone controls the second law. The
statistical distance `Δ` of these two triple laws is the left-hand side of Exercise 8.71,
`Δ[H, Φ_H(X), Z; H, Y, Z]`, which depends only on the two distributions. These primitive owners are
imported directly by `Ch8/Exercise_8_9_4.lean` and by the still-unformalized Theorems 8.37 and 8.38.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u v w x

namespace ProbabilityTheory

namespace PMF

variable {R : Type u} {S : Type v} {T : Type w} {V : Type x}

/-- `PMF.hashTripleLaw Φ q` is the law of the triple `(H, Φ_H(X), Z)`, where `H` is uniform over the
finite key set `R` and the pair `(X, Z)` has joint law `q : PMF (S × V)`, independent of `H`. Its
point mass at `(h, t, u)` is `|R|⁻¹ * ∑_{s : Φ h s = t} q (s, u)`, the uniform key mass times the
`q`-mass of the fiber of the hash `Φ h` through `t`. This is the concrete data owner of the first
law of clause (a) of the book's Exercise 8.71 (Exercise 8.9.4). -/
noncomputable def hashTripleLaw [Fintype R] [Fintype S] [Fintype T] [Fintype V] [DecidableEq T]
    (Φ : R → S → T) (q : PMF (S × V)) : PMF (R × T × V) :=
  PMF.ofFintype
    (fun p : R × T × V =>
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ s : S, if Φ p.1 s = p.2.1 then q (s, p.2.2) else 0)
    sorry

/-- Point-mass formula for `PMF.hashTripleLaw`: the mass of `(h, t, u)` is `|R|⁻¹` times the
`q`-mass of the fiber `{s : Φ h s = t}` at `u`. -/
theorem hashTripleLaw_apply [Fintype R] [Fintype S] [Fintype T] [Fintype V] [DecidableEq T]
    (Φ : R → S → T) (q : PMF (S × V)) (p : R × T × V) :
    hashTripleLaw Φ q p =
      (Fintype.card R : ℝ≥0∞)⁻¹ * ∑ s : S, if Φ p.1 s = p.2.1 then q (s, p.2.2) else 0 :=
  sorry

/-- `PMF.uniformTripleLaw q` is the law of the triple `(H, Y, Z)`, where `H` is uniform over the
finite key set `R`, `Y` is uniform over the finite target set `T`, and `Z` has the marginal law
`q.map Prod.snd` on `V`, all independent. Its point mass at `(h, t, u)` is
`|R|⁻¹ * |T|⁻¹ * P[Z = u]`. This is the concrete data owner of the second law of clause (a) of the
book's Exercise 8.71 (Exercise 8.9.4). -/
noncomputable def uniformTripleLaw [Fintype R] [Fintype T] [Fintype V]
    (q : PMF (S × V)) : PMF (R × T × V) :=
  PMF.ofFintype
    (fun p : R × T × V =>
      (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹ * ((q.map Prod.snd) p.2.2))
    sorry

/-- Point-mass formula for `PMF.uniformTripleLaw`: the mass of `(h, t, u)` is
`|R|⁻¹ * |T|⁻¹ * P[Z = u]`. -/
theorem uniformTripleLaw_apply [Fintype R] [Fintype T] [Fintype V]
    (q : PMF (S × V)) (p : R × T × V) :
    uniformTripleLaw q p =
      (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹ * ((q.map Prod.snd) p.2.2) :=
  sorry

end PMF

end ProbabilityTheory
