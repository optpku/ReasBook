/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Fintype.Pi

/-!
# The refusal state of Algorithm SEDL and its coefficient data

Foundation for Lemma 15.2.1 of Shoup, §15.2. Algorithm SEDL picks, for the `k + 1` relations it
collects, exponents `rᵢ, sᵢ ∈ I_q = {0, …, q - 1}` and an element `δᵢ = δ̂ᵢ ^ q` of the subgroup `H`
of `q`-th powers. Conditional on fixed smooth numbers `mᵢ`, the triples `(rᵢ, sᵢ, δᵢ)` are
independent and uniform on the fibres `Pᵢ`, the `sᵢ` are therefore independent and uniform on `I_q`,
the coefficients `cᵢ` are fixed and not all zero modulo `q`, and
`s = Σ cᵢ sᵢ` is uniform on `I_q`.

The probability content of Lemma 15.2.1 lives entirely in the exponent vector `(sᵢ)` and the fixed
coefficient vector `(cᵢ)`: the field `bᵢ : (ZMod p)ˣ` records the independent `H`-side factor `δᵢ`,
and the field `eᵢ : Fin q` records the exponent `sᵢ mod q`. The refusal condition is `Σ cᵢ eᵢ ≡ 0`
in `ZMod q`, which is the source's `s ≡ 0 (mod q)`.
-/

public section

namespace Ch15

/-- The source index set `I_q = {0, …, q - 1}` of exponents and coefficients, written as `Fin q`. -/
abbrev SEDLDigit (q : ℕ) : Type := Fin q

/-- The independent `H`-side factors `δᵢ` of one run of Algorithm SEDL, where `H` is the set of
`q`-th powers in `Z_p^*`: a family indexed by the `k + 1` collected relations. -/
abbrev sedlHFactors (p k : ℕ) : Type := Fin (k + 1) → (ZMod p)ˣ

/-- The exponent data `(sᵢ)` of one run of Algorithm SEDL, in the source's notation
`I_q = {0, …, q - 1}`: one residue in `I_q` per collected relation. -/
abbrev sedlExponentVector (q k : ℕ) : Type := Fin (k + 1) → SEDLDigit q

/-- The refusal state of Algorithm SEDL: the `H`-side factors `bᵢ = δᵢ` and the exponents `sᵢ`, for
the `k + 1` collected relations (the source's `i = 1, …, k + 1` is the index type
`Fin (k + 1)`). This is a concrete finite product type. -/
abbrev sedlRefusalSpace (p q k : ℕ) : Type := sedlHFactors p k × sedlExponentVector q k

/-- Defining companion for `sedlRefusalSpace`: the refusal state is the product of the `H`-factors
and the exponent vector. -/
theorem sedlRefusalSpace_def (p q k : ℕ) :
    sedlRefusalSpace p q k = (sedlHFactors p k × sedlExponentVector q k) :=
  rfl

/-- The source's coefficient vector `(c₁, …, c_{k+1})` of a run of Algorithm SEDL. -/
abbrev sedlCoefficient (q k : ℕ) : Type := Fin (k + 1) → SEDLDigit q

/-- The source condition that the coefficients `cᵢ` are not all zero modulo `q`, read through the
`ZMod q`-valued coefficients. It is kept as a predicate on the digit vector rather than a space of
solutions, so the same wording also describes the coefficients determined by the input. On `Fin q`
with `q` prime, a residue is nonzero exactly when its digit is nonzero, which is the source's
`not all the cᵢ are zero modulo q` for `cᵢ ∈ I_q`. -/
def sedlCoefficientsNonzero {q k : ℕ} (c : sedlCoefficient q k) : Prop :=
  ∃ i, (c i : ZMod q) ≠ 0

/-- Defining companion for `sedlCoefficientsNonzero`: some coefficient is nonzero in `ZMod q`. -/
theorem sedlCoefficientsNonzero_iff {q k : ℕ} (c : sedlCoefficient q k) :
    sedlCoefficientsNonzero c ↔ ∃ i, (c i : ZMod q) ≠ 0 :=
  Iff.rfl

/-- The set of admissible coefficient vectors: those not all zero modulo `q`. -/
def sedlFailureSubspace (q k : ℕ) : Set (sedlCoefficient q k) :=
  {c | sedlCoefficientsNonzero c}

/-- Membership companion for `sedlFailureSubspace`: a coefficient vector is admissible exactly when
some of its entries is nonzero modulo `q`. -/
theorem sedlFailureSubspace_mem_iff {q k : ℕ} (c : sedlCoefficient q k) :
    c ∈ sedlFailureSubspace q k ↔ ∃ i, (c i : ZMod q) ≠ 0 :=
  Iff.rfl

/-- The source's sum `s = Σᵢ cᵢ sᵢ`, computed in `ZMod q` (the source's `s mod q`). -/
noncomputable def sedlWeightedSum {q k : ℕ} (c : sedlCoefficient q k) (e : sedlExponentVector q k) :
    ZMod q :=
  ∑ i, (c i : ZMod q) * (e i : ZMod q)

/-- Defining companion for `sedlWeightedSum`: the weighted sum is the `ZMod q`-valued linear
combination `Σᵢ cᵢ sᵢ`. -/
theorem sedlWeightedSum_def {q k : ℕ} (c : sedlCoefficient q k) (e : sedlExponentVector q k) :
    sedlWeightedSum c e = ∑ i, (c i : ZMod q) * (e i : ZMod q) := by
  unfold sedlWeightedSum
  rfl

/-- The refusal condition in the source's reduced form: the fixed (not all zero modulo `q`)
coefficients and the exponents satisfy `Σᵢ cᵢ sᵢ ≡ 0 (mod q)`. -/
def isSEDLFailure {q k : ℕ} (c : sedlCoefficient q k) (e : sedlExponentVector q k) : Prop :=
  sedlWeightedSum c e = 0

/-- Defining companion for `isSEDLFailure`: failure of the exponent layer is the vanishing of the
weighted sum `Σᵢ cᵢ sᵢ` in `ZMod q`. -/
theorem isSEDLFailure_iff {q k : ℕ} (c : sedlCoefficient q k) (e : sedlExponentVector q k) :
    isSEDLFailure c e ↔ ∑ i, (c i : ZMod q) * (e i : ZMod q) = 0 :=
  Iff.rfl

/-- The refusal event inside the refusal space: the source's "algorithm outputs failure", i.e. the
weighted exponent sum `Σᵢ cᵢ sᵢ` vanishes modulo `q`. The `H`-factors `bᵢ` do not enter the
event. -/
def sedlRefusalEvent {p q k : ℕ} (c : sedlCoefficient q k) :
    Set (sedlRefusalSpace p q k) :=
  {ω | isSEDLFailure c ω.2}

/-- Membership companion for `sedlRefusalEvent`: a state is a refusal exactly when its exponents
satisfy `Σᵢ cᵢ sᵢ ≡ 0 (mod q)`. -/
theorem sedlRefusalEvent_mem_iff {p q k : ℕ} (c : sedlCoefficient q k)
    (ω : sedlRefusalSpace p q k) :
    ω ∈ sedlRefusalEvent c ↔ ∑ i, (c i : ZMod q) * (ω.2 i : ZMod q) = 0 :=
  Iff.rfl

/-- The refusal probability of Algorithm SEDL for fixed admissible coefficients `c`: the uniform
measure of the refusal event on the finite refusal space, i.e. the source's `P[𝓕 ∣ 𝓑]` for a run
with fixed smooth numbers (hence fixed coefficients) and independent uniform exponent data. -/
noncomputable def sedlFailureProbability (p q k : ℕ) (c : sedlCoefficient q k) : ENNReal :=
  ProbabilityTheory.uniformOn (Set.univ : Set (sedlRefusalSpace p q k)) (sedlRefusalEvent c)

/-- Defining companion for `sedlFailureProbability`: the refusal probability is the uniform mass of
the refusal event. -/
theorem sedlFailureProbability_def (p q k : ℕ) (c : sedlCoefficient q k) :
    sedlFailureProbability p q k c =
      ProbabilityTheory.uniformOn (Set.univ : Set (sedlRefusalSpace p q k))
        (sedlRefusalEvent c) := by
  unfold sedlFailureProbability
  rfl

end Ch15

end
