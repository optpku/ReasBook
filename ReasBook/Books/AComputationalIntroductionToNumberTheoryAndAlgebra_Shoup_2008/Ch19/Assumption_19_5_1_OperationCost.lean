/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_5_1_Setup
public import Mathlib.Data.Nat.Prime.Defs

/-!
# The operation-cost convention of `Assumption 19.5.1`

Shoup's §20 "Algorithms for finite fields" adds to the standing finite-field setup of
`Remark 19.5.1` the cost convention that is analyzed throughout the chapter:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 540.




The reusable carrier for this convention is the `Type`-valued structure `OperationCostModel`,
parameterized by the characteristic `p`, exponent `w`, prime certificate `p.Prime`, and the ambient
finite field `F`. It records the source's explicit cardinality `q`, the standing condition
`q = p ^ w`, and a cost function `fieldOperationCount : ℕ → ℕ` giving the number of "operations in
`F`" charged for a batch of field computations of the given size.

The source's normalization — a random element counts as one operation in `F` — is exposed by the
named cost `OperationCostModel.randomElementCharge`, whose successor law
`OperationCostModel.randomElementCharge_succ` charges exactly one further operation for each
further generated element.

## Translation

* The source's "operation in `F`" is represented by the natural-number count
  `randomElementCharge`, which increases by exactly `1` for each additional generated element;
  ordinary arithmetic and comparison operations are counted separately by `fieldOperationCount`,
  whose value is a model parameter rather than an assumed formula: the source states no law
  relating arithmetic costs to random generations.
* The source's usual arithmetic and comparison operations are carried by the ambient `Field F`
  API; no separate operation vocabulary is introduced for them.
* `p`, `w`, `q` remain explicit natural-number data, matching `Ch19.FiniteFieldComputationModel`.
-/

public section

namespace Ch19

universe u

variable {p w : ℕ} {F : Type u} [Field F] [Finite F] [CharP F p] {hprime : p.Prime}

/-- The operation-cost convention of `Assumption 19.5.1`: for the finite field `F` of
characteristic `p` and exponent `w`, the data the chapter's algorithms use are the cardinality
`q` with its standing condition `q = p ^ w`, and the charged operation count
`fieldOperationCount` of a batch of field computations. The numerical fields are the source's
concrete data; the `Prop` field records the source's cardinality condition. No instance
declaration refers to this structure. -/
structure OperationCostModel (p w : ℕ) (F : Type u) [Field F] [Finite F] [CharP F p]
    (hprime : p.Prime) where
  /-- The source's `q`: the cardinality of the finite field `F`, available to algorithms. -/
  q : ℕ
  /-- The source's standing condition `q = p ^ w`. -/
  cardinality_eq_pow : q = p ^ w
  /-- The cardinality belongs to the actual field. -/
  cardinality_eq_natCard : q = Nat.card F
  /-- The charged number of operations in `F` for a batch of field computations of the given
  size (counted in the usual arithmetic operations). -/
  fieldOperationCount : ℕ → ℕ

/-- The source's explicit `q` on the cost carrier is the supplied `q = p ^ w` of the model. -/
theorem OperationCostModel.cardinality_eq_pow_field (C : OperationCostModel p w F hprime) :
    C.q = p ^ w :=
  sorry

/-- The source's charge for a batch of `n` random-element generations, counting one "operation in
`F`" per generated element. This is deterministic cost data, not constrained by an inequality
field. -/
def OperationCostModel.randomElementCharge (C : OperationCostModel p w F hprime) : ℕ → ℕ :=
  fun n ↦ n

/-- `Assumption 19.5.1`: generating `n` random elements of `F` counts as `n` operations in `F`,
one per generated element, alongside the usual arithmetic and comparison operations. -/
theorem OperationCostModel.randomElementCharge_succ (C : OperationCostModel p w F hprime)
    (n : ℕ) : OperationCostModel.randomElementCharge C (n + 1) =
      OperationCostModel.randomElementCharge C n + 1 :=
  sorry

/-- Bridge from the cost carrier's `q` to mathlib's canonical cardinality `Fintype.card F`. -/
theorem OperationCostModel.cardinality_eq_card [Fintype F]
    (C : OperationCostModel p w F hprime) : C.q = Fintype.card F :=
  sorry

/-- The source-semantic spec bundle of the cost carrier: the source's explicit cardinality `q` is
`p ^ w` and is the canonical cardinality `Fintype.card F` of the ambient field. -/
theorem OperationCostModel.spec [Fintype F] (C : OperationCostModel p w F hprime) :
    C.q = p ^ w ∧ C.q = Fintype.card F :=
  sorry

/-- Compatibility bridge between the cost carrier and the standing finite-field setup: the two
carriers record the same source cardinality. -/
theorem OperationCostModel.randomElement_eq (M : FiniteFieldComputationModel p w F)
    (C : OperationCostModel p w F hprime) : C.q = M.q :=
  sorry

/-- The structure floor of `OperationCostModel`: build the convention from the prime `p`, the
exponent `w`, the cardinality `q` with its consistency proof, and the operation-count function.
No instance declaration refers to `OperationCostModel`. -/
def mkOperationCostModel (p w : ℕ) (F : Type u) [Field F] [Finite F] [CharP F p]
    (hprime : p.Prime) (q : ℕ) (hq : q = p ^ w) (hcard : q = Nat.card F)
    (fieldOperationCount : ℕ → ℕ) :
    OperationCostModel p w F hprime where
  q := q
  cardinality_eq_pow := hq
  cardinality_eq_natCard := hcard
  fieldOperationCount := fieldOperationCount

/-- The cardinality of
`mkOperationCostModel p w F hprime q hq hcard fieldOperationCount` is the supplied `q`. -/
theorem mkOperationCostModel_cardinality (p w : ℕ) (F : Type u) [Field F] [Finite F] [CharP F p]
    (hprime : p.Prime) (q : ℕ) (hq : q = p ^ w) (hcard : q = Nat.card F)
    (fieldOperationCount : ℕ → ℕ) :
    (mkOperationCostModel p w F hprime q hq hcard fieldOperationCount).q = q :=
  sorry

/-- The operation-count function of
`mkOperationCostModel p w F hprime q hq hcard fieldOperationCount` is the supplied one. -/
theorem mkOperationCostModel_fieldOperationCount (p w : ℕ) (F : Type u) [Field F] [Finite F]
    [CharP F p] (hprime : p.Prime) (q : ℕ) (hq : q = p ^ w) (hcard : q = Nat.card F)
    (fieldOperationCount : ℕ → ℕ) :
    (mkOperationCostModel p w F hprime q hq hcard fieldOperationCount).fieldOperationCount =
      fieldOperationCount :=
  sorry

/-- Characterisation of the constructible cost-model data: a pair `(q, cost)` occurs as the
cardinality and operation-count function of some `OperationCostModel p w F hprime` exactly when
`q = p ^ w`. The one-unit random-generation charge is exposed separately by
`OperationCostModel.randomElementCharge`. -/
theorem mkOperationCostModel_iff (hprime : p.Prime) (q : ℕ) (fieldOperationCount : ℕ → ℕ) :
    (∃ C : OperationCostModel p w F hprime,
        C.q = q ∧ C.fieldOperationCount = fieldOperationCount) ↔ q = p ^ w ∧ q = Nat.card F :=
  sorry

end Ch19
