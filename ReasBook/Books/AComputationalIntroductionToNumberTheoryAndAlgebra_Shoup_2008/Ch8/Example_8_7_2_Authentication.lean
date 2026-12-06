/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Message authentication from pairwise independent hash families (Example 8.35)

Alice and Bob share a key `H` uniform over a finite key set `R` and a pairwise independent hash
family `Φ : R → S → T`. Alice sends `X` together with the authentication tag `Y = Φ H X`,
and Bob accepts a received pair `(X', Y')` exactly when `Φ H X' = Y'`. An adversary seeing
`(X, Y)` replaces the pair by the deterministic images `X' = f (X, Y)`, `Y' = g (X, Y)`; it
*fools Bob* when Bob accepts and the message was modified, `Φ H X' = Y'` and `X' ≠ X`.

The source proves, with `m := |T|`, that `P[F] ≤ 1/m` for the fooling event `F`. The reusable
vocabulary lives here: the received pair `receivedInput`/`receivedTag`, the predicate `foolsBob`,
the concrete count `adversaryFiber` of key-message pairs fooling Bob with its decomposition into the
pair fibers `pairFiber` of §8.7, and the bound `foolsBob_le_one_div_card`, together with its
pairwise-independent specialization.
-/

open scoped BigOperators ENNReal

public section

universe u v w

namespace HashFamily

variable {R : Type u} {S : Type v} {T : Type w}
variable [Fintype R] [Fintype S]

/-- The message `X' := f (X, Y)` that the adversary sends to Bob, as a function of the sample point:
`ω ↦ f (X ω) (Φ (H ω) (X ω))`. -/
def receivedInput (Φ : R → S → T) {Ω : Type*} (X : Ω → S) (H : Ω → R)
    (f : S → T → S) (_g : S → T → T) (ω : Ω) : S :=
  f (X ω) (Φ (H ω) (X ω))

/-- The tag `Y' := g (X, Y)` that the adversary sends to Bob, as a function of the sample point:
`ω ↦ g (X ω) (Φ (H ω) (X ω))`. -/
def receivedTag (Φ : R → S → T) {Ω : Type*} (X : Ω → S) (H : Ω → R)
    (_f : S → T → S) (g : S → T → T) (ω : Ω) : T :=
  g (X ω) (Φ (H ω) (X ω))

/-- The source's fooling event: on the sample point `ω`, the adversary fools Bob when Bob accepts
the received pair, `Φ (H ω) (X' ω) = Y' ω`, and the message was modified, `X' ω ≠ X ω`,
where `X' := receivedInput Φ X H f g` and `Y' := receivedTag Φ X H f g`. -/
def foolsBob (Φ : R → S → T) {Ω : Type*} (X : Ω → S) (H : Ω → R)
    (f : S → T → S) (g : S → T → T) (ω : Ω) : Prop :=
  Φ (H ω) (receivedInput Φ X H f g ω) = receivedTag Φ X H f g ω ∧
    receivedInput Φ X H f g ω ≠ X ω

/-- Specification of `foolsBob`: the fooling event holds at `ω` exactly when
`Φ (H ω) (f (X ω) (Φ (H ω) (X ω))) = g (X ω) (Φ (H ω) (X ω))` and
`f (X ω) (Φ (H ω) (X ω)) ≠ X ω`. -/
theorem foolsBob_iff (Φ : R → S → T) {Ω : Type*} (X : Ω → S) (H : Ω → R)
    (f : S → T → S) (g : S → T → T) (ω : Ω) :
    foolsBob Φ X H f g ω ↔
      Φ (H ω) (f (X ω) (Φ (H ω) (X ω))) = g (X ω) (Φ (H ω) (X ω)) ∧
        f (X ω) (Φ (H ω) (X ω)) ≠ X ω :=
  sorry

/-- The fooling set of the source: the sample points `ω` at which the adversary fools Bob. -/
def foolsBobSet (Φ : R → S → T) {Ω : Type*} (X : Ω → S) (H : Ω → R)
    (f : S → T → S) (g : S → T → T) : Set Ω :=
  {ω | foolsBob Φ X H f g ω}

/-- Membership form of the fooling set: `ω` belongs to it exactly when `foolsBob` holds at `ω`. -/
theorem mem_foolsBobSet_iff {Φ : R → S → T} {Ω : Type*} {X : Ω → S} {H : Ω → R}
    {f : S → T → S} {g : S → T → T} {ω : Ω} :
    ω ∈ foolsBobSet Φ X H f g ↔ foolsBob Φ X H f g ω :=
  sorry


variable [DecidableEq R] [DecidableEq S]

/-- The concrete set of keys on which the adversary fools Bob at a fixed message `s`: the keys
`r` with `f s (Φ r s) ≠ s` and `Φ r (f s (Φ r s)) = g s (Φ r (f s (Φ r s)))`. This is the
non-Prop data behind the conditional fooling mass `P[fools Bob | X = s]`. -/
def foolingKeys (Φ : R → S → T) [DecidableEq T] (f : S → T → S) (g : S → T → T)
    (s : S) : Finset R :=
  (Finset.univ : Finset R).filter
    (fun r ↦ f s (Φ r s) ≠ s ∧ Φ r (f s (Φ r s)) = g s (Φ r (f s (Φ r s))))

/-- Specification of `foolingKeys`: a key `r` is counted exactly when the adversary's replacement
`f s (Φ r s)` differs from `s` and `r` authenticates it against the adversary's tag. -/
theorem mem_foolingKeys_iff {Φ : R → S → T} [DecidableEq T] {f : S → T → S}
    {g : S → T → T} {s : S} {r : R} :
    r ∈ foolingKeys Φ f g s ↔
      f s (Φ r s) ≠ s ∧ Φ r (f s (Φ r s)) = g s (Φ r (f s (Φ r s))) :=
  sorry

/-- Cardinality normal form of `foolingKeys` in terms of the filtering predicate. -/
theorem foolingKeys_card (Φ : R → S → T) [DecidableEq T] (f : S → T → S)
    (g : S → T → T) (s : S) :
    (foolingKeys Φ f g s).card =
      ((Finset.univ : Finset R).filter
        (fun r ↦ f s (Φ r s) ≠ s ∧ Φ r (f s (Φ r s)) = g s (Φ r (f s (Φ r s))))).card :=
  sorry

/-- The message `X` and the secret key `H` are independent with `H` uniform on `R`, at the level of
the observed pair `(X, Φ H X)`: the joint mass factors as
`P[X = s, Φ H X = t] = P[X = s] · P[Φ H s = t] = μ s · |T|⁻¹`. This is the hypothesis of the
source, which assumes `X` and `H` independent (and makes no assumption on the law of `X`); it is
recorded as explicit finite mass data at the `(s, t)` layer. -/
structure IsIndependentOfKeys (Φ : R → S → T) [Fintype R] [Fintype T] [DecidableEq T]
    (μ : PMF S) : Prop where
  /-- Uniform-key point mass of the tag: `P[Φ H s = t] = |T|⁻¹` averaged over the uniform key. -/
  keyMass_eq : ∀ s : S, ∀ t : T,
    (∑ r : R, if Φ r s = t then 1 else 0 : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ =
      (Fintype.card T : ℝ≥0∞)⁻¹
  /-- The message law and the uniform key are independent: the joint mass of `X = s` and
  `Φ H X = t` is `P[X = s] · P[Φ H s = t]`. -/
  jointMass_eq : ∀ s : S, ∀ t : T,
    μ s * (Fintype.card T : ℝ≥0∞)⁻¹ =
      μ s * ((∑ r : R, if Φ r s = t then 1 else 0 : ℝ≥0∞) *
        (Fintype.card R : ℝ≥0∞)⁻¹)

/-- Specification of `IsIndependentOfKeys`: it consists exactly of the uniform tag mass
`P[Φ H s = t] = |T|⁻¹` together with the factorization of the joint mass of the message and its
authentication tag. -/
theorem isIndependentOfKeys_iff (Φ : R → S → T) [Fintype T] [DecidableEq T]
    (μ : PMF S) :
    IsIndependentOfKeys Φ μ ↔
      ((∀ s : S, ∀ t : T,
          (∑ r : R, if Φ r s = t then 1 else 0 : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ =
            (Fintype.card T : ℝ≥0∞)⁻¹) ∧
        ∀ s : S, ∀ t : T,
          μ s * (Fintype.card T : ℝ≥0∞)⁻¹ =
            μ s * ((∑ r : R, if Φ r s = t then 1 else 0 : ℝ≥0∞) *
              (Fintype.card R : ℝ≥0∞)⁻¹)) :=
  sorry

/-- Projection companion of `IsIndependentOfKeys`: under the independence hypothesis, the
uniform-key point mass of the observed tag is the source's `P[Φ H s = t] = 1/m`. -/
theorem IsIndependentOfKeys.keyMass_eq' {Φ : R → S → T} [Fintype T] [DecidableEq T]
    {μ : PMF S} (h : IsIndependentOfKeys Φ μ) (s : S) (t : T) :
    (∑ r : R, if Φ r s = t then 1 else 0 : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ =
      (Fintype.card T : ℝ≥0∞)⁻¹ :=
  h.keyMass_eq s t

/-- The fooling keys for the fixed message `s` whose observed tag is `t`: the keys of
`foolingKeys Φ f g s` with `Φ r s = t`. This is the concrete `(s, t)` fiber
`{r | Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s}` behind the source's per-pair bound. -/
def keyFiber (Φ : R → S → T) [DecidableEq T] (f : S → T → S) (g : S → T → T)
    (s : S) (t : T) : Finset R :=
  (foolingKeys Φ f g s).filter (fun r ↦ Φ r s = t)

/-- Specification of `keyFiber`: a key `r` lies in the `(s, t)` fiber exactly when
`Φ r s = t`, the adversary's replacement is authenticated, and `f s t ≠ s`. -/
theorem mem_keyFiber_iff {Φ : R → S → T} [DecidableEq T] {f : S → T → S}
    {g : S → T → T} {s : S} {t : T} {r : R} :
    r ∈ keyFiber Φ f g s t ↔ Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s :=
  sorry

/-- The `(s, t)` fiber as a key-universe filter, the form matching `pairFiber` of §8.7. -/
theorem keyFiber_eq_filter (Φ : R → S → T) [DecidableEq T] (f : S → T → S)
    (g : S → T → T) (s : S) (t : T) :
    keyFiber Φ f g s t =
      (Finset.univ : Finset R).filter
        (fun r ↦ Φ r s = t ∧ Φ r (f s t) = g s t ∧ f s t ≠ s) :=
  sorry

/-- The `(s, t)` fiber is contained in the pair fiber at `s`, `f s t` with values `t`, `g s t`. -/
theorem keyFiber_subset_pairFiber (Φ : R → S → T) [DecidableEq T] (f : S → T → S)
    (g : S → T → T) (s : S) (t : T) :
    keyFiber Φ f g s t ⊆ pairFiber Φ s (f s t) t (g s t) :=
  sorry

/-- The uniform-key mass of the `(s, t)` fiber, i.e. the conditional key mass
`P[Φ H s = t ∧ Φ H (f s t) = g s t ∧ f s t ≠ s]` for `H` uniform on `R`. This is the datum
controlled by the `1/m²` per-pair bound. -/
noncomputable def keyMass (Φ : R → S → T) [DecidableEq T] (f : S → T → S)
    (g : S → T → T) (s : S) (t : T) : ℝ≥0∞ :=
  ((keyFiber Φ f g s t).card : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹

/-- Specification of `keyMass`: it is the uniform-key mass of the concrete `(s, t)` fiber
`keyFiber`. -/
theorem keyMass_apply (Φ : R → S → T) [DecidableEq T] (f : S → T → S) (g : S → T → T)
    (s : S) (t : T) :
    keyMass Φ f g s t =
      ((keyFiber Φ f g s t).card : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ :=
  sorry

/-- The expected fooling mass of the source: the law of total probability over the observed pair
`(s, t)`, `P[ℱ] = ∑_s ∑_t P[X = s, Φ H s = t] · P[fools Bob at (s, t)]`, with the pair mass
`P[X = s, Φ H s = t] = μ s · |T|⁻¹` and the conditional key mass `keyMass` of the `(s, t)` fiber. -/
noncomputable def foolsBobMass (Φ : R → S → T) [Fintype T] [DecidableEq T] (f : S → T → S)
    (g : S → T → T) (μ : PMF S) : ℝ≥0∞ :=
  ∑ s : S, ∑ t : T, μ s * (Fintype.card T : ℝ≥0∞)⁻¹ * keyMass Φ f g s t

/-- Formula for `foolsBobMass`: the double sum over the observed message `s` and tag `t` of the
pair mass `μ s · |T|⁻¹` against the conditional key mass `keyMass`. -/
theorem foolsBobMass_apply (Φ : R → S → T) [Fintype T] [DecidableEq T] (f : S → T → S)
    (g : S → T → T) (μ : PMF S) :
    foolsBobMass Φ f g μ =
      ∑ s : S, ∑ t : T, μ s * (Fintype.card T : ℝ≥0∞)⁻¹ * keyMass Φ f g s t :=
  sorry

end HashFamily
