/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_7_2_Authentication
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import Mathlib.Probability.Distributions.Uniform

/-!
# Example 8.7.2 — message authentication from a pairwise independent hash family

The source states this as Example 8.35: Alice and Bob share a random key `H` uniform over the key
set `R` of a pairwise independent hash family `Φ : R → S → T`; Alice's message `X` is
independent of `H`; Alice sends the tag `Y = Φ H X`; Bob accepts `(X', Y')` when `Φ H X' = Y'`;
and an adversary `(f, g)` replacing `(X, Y)` by `(f (X, Y), g (X, Y))` *fools Bob* when
`Φ H X' = Y'` and `X' ≠ X`.
With `m := |T|`, the fooling event `ℱ` satisfies `P[ℱ] ≤ 1/m`. The source's calculation is the law
of total probability over the observed pair `(s, t)`: the pair mass is
`P[X = s, Φ H s = t] = μ s / m` (uniform `H`, independent of `X`), and the conditional key mass of
the `(s, t)` fiber `Φ H s = t ∧ Φ H (f s t) = g s t` is at most `1/m²` by pairwise independence.
Summing the product over `t` gives `1/m`.

The reusable objects — `foolsBob`, `foolsBobSet`, `receivedInput`, `receivedTag`, `foolingKeys`,
`keyFiber`, and the mass functions `keyMass`/`foolsBobMass` — live in
`Ch8.Example_8_7_2_Authentication`. Here `P[ℱ]` is built on the literal source hypotheses: the
uniform key law `PMF.uniformOfFintype R` and an independent message law `μ : PMF S`, so the pair
mass is `(PMF.uniformOfFintype R) r * μ s`. The entries below record the source statement, its
double-sum form, the per-pair bound, and atomic companions. -/

open HashFamily
open scoped BigOperators ENNReal

public section

universe u v w

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}
variable [Fintype R] [Nonempty R] [Fintype S] [Nonempty S]
variable [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq R] [DecidableEq S]

/-- The uniform-key mass of the `(s, t)` fiber for the source's *uniform* key law: the probability
`P[Φ H s = t ∧ Φ H (f s t) = g s t ∧ f s t ≠ s]` with `H` uniform on `R`, i.e. the sum of the
uniform point masses `(PMF.uniformOfFintype R) r` over the concrete fiber `keyFiber`. -/
noncomputable def keyMassOf (Φ : R → S → T) (f : S → T → S) (g : S → T → T) (s : S)
    (t : T) : ℝ≥0∞ :=
  ∑ r : R,
    (PMF.uniformOfFintype R) r *
      (if Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s then 1 else 0)

/-- Specification of `keyMassOf`: summing the uniform key mass over the concrete fiber
`keyFiber` gives `keyMassOf`, and agreement of `Φ r s` with `t` is what selects the fiber. -/
theorem keyMassOf_eq_sum_keyFiber (Φ : R → S → T) (f : S → T → S) (g : S → T → T)
    (s : S) (t : T) :
    keyMassOf Φ f g s t =
      ∑ r : R, (PMF.uniformOfFintype R) r * (if r ∈ keyFiber Φ f g s t then 1 else 0) :=
  sorry

/-- The fooling mass `P[ℱ]` of the source on the stated probability model: `H` is uniform on `R`
(`PMF.uniformOfFintype R`), `X` has law `μ : PMF S` and is independent of `H`, and
`(X, Y) = (X, Φ H X)` is replaced by `(f (X, Y), g (X, Y))`. By the law of total probability over
the observed pair `(s, t)` this is `∑_s ∑_t μ s · keyMassOf Φ f g s t`. -/
noncomputable def foolsBobMassOf (Φ : R → S → T) (f : S → T → S) (g : S → T → T)
    (μ : PMF S) : ℝ≥0∞ :=
  ∑ s : S, ∑ t : T, μ s * keyMassOf Φ f g s t

/-- Formula for `foolsBobMassOf`: the double sum over the observed message `s` and tag `t` of the
message mass `μ s` against the uniform-key fiber mass `keyMassOf`. -/
theorem foolsBobMassOf_apply (Φ : R → S → T) (f : S → T → S) (g : S → T → T) (μ : PMF S) :
    foolsBobMassOf Φ f g μ = ∑ s : S, ∑ t : T, μ s * keyMassOf Φ f g s t :=
  sorry

/-- Example 8.7.2 (1) (source numbering Example 8.35). For a pairwise independent hash family
`Φ : R → S → T` with finite nonempty key and tag sets, the uniform key `H` on `R`, an arbitrary
message law `μ` on `S` independent of `H`, and any deterministic adversary `(f, g)`, the fooling
mass `P[ℱ] = foolsBobMassOf Φ f g μ` is at most `1/m` with `m := |T|`, i.e. at most
`(Fintype.card T : ℝ≥0∞)⁻¹`. -/
theorem foolsBob_mass_le_inv_card (Φ : R → S → T) (f : S → T → S) (g : S → T → T)
    (μ : PMF S) (hPair : IsPairwiseIndependent Φ) :
    foolsBobMassOf Φ f g μ ≤ (Fintype.card T : ℝ≥0∞)⁻¹ :=
  sorry

/-- Example 8.7.2 (2) (companion of the bound): the fooling mass is the explicit double sum over the observed
message `s` and observed tag `t` of `μ s` times the uniform-key fraction of keys realizing `Φ r s = t`, the adversary's replacement `Φ r (f s t) = g s t`, and `f s t ≠ s`. -/
theorem foolsBob_mass_le_inv_card_spec (Φ : R → S → T) (f : S → T → S) (g : S → T → T)
    (μ : PMF S) :
    foolsBobMassOf Φ f g μ =
      ∑ s : S, ∑ t : T,
        (μ s * (∑ r : R, if Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s then 1 else 0)) *
          (Fintype.card R : ℝ≥0∞)⁻¹ :=
  sorry

/-- Example 8.7.2 (3) (companion of the bound): the per-pair key bound behind the source's calculation. For any message
`s` and observed tag `t`, the uniform-key mass of the `(s, t)` fiber
`Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s` is at most `1/m²`, i.e. at most
`(Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹`. -/
theorem keyMass_le_inv_card_sq (Φ : R → S → T) (f : S → T → S) (g : S → T → T)
    (hPair : IsPairwiseIndependent Φ) (s : S) (t : T) :
    (∑ r : R, if Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s then 1 else 0) *
        (Fintype.card R : ℝ≥0∞)⁻¹ ≤
      (Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹ :=
  sorry

/-- Example 8.7.2 (4) (companion of the bound): the key-fiber form of the per-pair bound. The fraction of keys `r` in the
`(s, t)` fiber `keyFiber` is at most `1/m²`. -/
theorem keyMass_le_inv_card_sq_card (Φ : R → S → T) (f : S → T → S) (g : S → T → T)
    (hPair : IsPairwiseIndependent Φ) (s : S) (t : T) :
    ((keyFiber Φ f g s t).card : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ ≤
      (Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹ :=
  sorry

/-- Example 8.7.2 (5) (companion of the bound): the specification of the indicator sum in `foolsBob_mass_le_inv_card_spec`:
the weight of the candidate pair `(s, t)` is the cardinality of the `(s, t)` fiber `keyFiber`. -/
theorem foolsBob_mass_le_inv_card_spec_card (Φ : R → S → T) (f : S → T → S)
    (g : S → T → T) (s : S) (t : T) :
    (∑ r : R, if Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s then 1 else 0) =
      (keyFiber Φ f g s t).card :=
  sorry

end HashFamily
