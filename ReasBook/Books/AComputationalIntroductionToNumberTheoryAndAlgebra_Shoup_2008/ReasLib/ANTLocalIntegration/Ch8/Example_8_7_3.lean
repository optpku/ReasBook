/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_12_Evaluation
public import Mathlib.Probability.Distributions.Uniform

/-!
# Example 8.7.3: the two-parameter linear hash family over `ZMod p`

Specializing the polynomial hash family of Example 8.3.12 (the source's Example 8.27) to `k = 2`,
for each prime `p` the family `{Φ_r}_{r ∈ R}` with `R = ZMod p × ZMod p` and
`Φ_r(s) = r.1 + r.2 * s` is a pairwise independent family of hash functions from `ZMod p` to
`ZMod p`. The pair `(r.1, r.2)` plays the role of the source's coefficient vector `(r₀, r₁)`.
-/

open HashFamily ProbabilityTheory

public section

namespace HashFamily

/-- The two-parameter linear hash family of Example 8.7.3: for the coefficient vector
`r = (r.1, r.2)` modelled as a pair in `ZMod p × ZMod p`, the hash function `Φ_r` sends the input
`s : ZMod p` to `r.1 + r.2 * s`. This is the `k = 2` case of the evaluation family of
Example 8.3.12. -/
def linearHash (p : ℕ) (r : ZMod p × ZMod p) (s : ZMod p) : ZMod p :=
  r.1 + r.2 * s

/-- Value formula for `linearHash`: `Φ_r(s) = r₀ + r₁ s` with `r = (r₀, r₁)`. -/
theorem linearHash_apply (p : ℕ) (r : ZMod p × ZMod p) (s : ZMod p) :
    linearHash p r s = r.1 + r.2 * s :=
  sorry

/-- Bridge to Example 8.3.12: after `k = 2`, the evaluation family
`ProbabilityTheory.evalAt s ![r.1, r.2] = r.1 + r.2 * s` is exactly `linearHash p r`, since its
defining sum over `Fin 2` expands to the two terms `r.1 + r.2 * s`. -/
theorem evalAt_linearHash (p : ℕ) (r : ZMod p × ZMod p) (s : ZMod p) :
    ProbabilityTheory.evalAt s ![r.1, r.2] = linearHash p r s :=
  sorry

/-- The concrete fiber of `linearHash` at the prescribed value pair `(t, t')` consists of the key
pairs `(r₀, r₁)` solving the two linear equations `r₀ + r₁ s = t` and `r₀ + r₁ s' = t'`. -/
theorem linearHash_pairFiber {p : ℕ} [NeZero p] (r : ZMod p × ZMod p) (s s' : ZMod p)
    (t t' : ZMod p) :
    r ∈ pairFiber (linearHash p) s s' t t' ↔ r.1 + r.2 * s = t ∧ r.1 + r.2 * s' = t' :=
  sorry

/-- For a prime `p` and distinct inputs `s ≠ s'`, every value pair `(t, t')` is attained by exactly
one key `r ∈ ZMod p × ZMod p`: the two-parameter linear hash is exactly uniform on `T × T`. -/
theorem pairFiber_linearHash_card {p : ℕ} [Fact p.Prime] {s s' : ZMod p} (h : s ≠ s')
    (t t' : ZMod p) :
    (pairFiber (linearHash p) s s' t t').card = 1 :=
  sorry

/-- Example 8.7.3. Setting `k := 2` in Example 8.3.12, for each prime `p` the family
`{Φ_r}_{r ∈ ZMod p × ZMod p}` with `Φ_r(s) = r₀ + r₁ s` is a pairwise independent family of hash
functions from `ZMod p` to `ZMod p`: for all distinct inputs the pair of values is uniformly
distributed, i.e. `IsPairwiseIndependent (linearHash p)` in the counting form of §8.7. -/
theorem linearHash_isPairwiseIndependent (p : ℕ) [Fact p.Prime] :
    IsPairwiseIndependent (linearHash p) :=
  sorry

/-- The two-parameter linear hash family is *universal* (the source's `1/m`-almost universal
family, Remark 8.7.2): its collision probability is at most `1/|ZMod p|` for distinct inputs. -/
theorem isUniversal_linearHash (p : ℕ) [Fact p.Prime] :
    IsUniversal (linearHash p) :=
  sorry

/-- The source's "uniformly distributed" wording: with the key uniform on `ZMod p × ZMod p` and a
fixed input `s`, the induced law of `Φ_r(s) = r₀ + r₁ s` is uniform on `ZMod p`, i.e. the pushforward pmf equals
`PMF.uniformOfFintype (ZMod p)`. -/
theorem uniform_linearHash (p : ℕ) [Fact p.Prime] (s : ZMod p) :
    (PMF.uniformOfFintype (ZMod p × ZMod p)).map (linearHash p · s) =
      PMF.uniformOfFintype (ZMod p) :=
  sorry

end HashFamily
