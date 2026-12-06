/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_6

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_4_Reduction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_1_Parameters
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_6_1

/-!
# Exercise 11.6.4: deterministic poly-time equivalence of the problems of Exercise 11.10

Source (Shoup, Exercise 11.10, §11.3 *The Diffie–Hellman key establishment protocol*): fix a prime
`p`, a prime `q` dividing `p - 1` and `γ ∈ Z_p^*` generating a subgroup `G = ⟨γ⟩` of order `q`.
Given `α = γ ^ x`, `β = γ ^ y` in `G`, consider the problems of computing

(a) `γ ^ (x * y)` from `α, β` — the Diffie–Hellman problem;
(b) `γ ^ (x ^ 2)` from `α`;
(c) `γ ^ (x * y')` from `α, β` with `β ≠ 1`, where `y' = y ^ (-1) mod q`;
(d) `γ ^ x'` from `α` with `α ≠ 1`, where `x' = x ^ (-1) mod q`.

The exercise asks to show that these problems are deterministic poly-time equivalent, with
reductions preserving the values of `p`, `q` and `γ`.

Formalization. The fixed data `(p, q, γ)` reuse `DiscreteLog.DiffieHellmanParameters`, and the
subgroup `G = ⟨γ⟩` reuses `Subgroup.zpowers γ`. Each problem is a decision problem on an instance
type carrying `(p, q, γ)`, the subgroup elements, and the public value whose power-preimage is
asked for; the instance stores the exponents `x = log_γ α`, `y = log_γ β` as witnesses (the
source's `log_γ`), together with the canonical-residue hypotheses `x < q`, `y < q`, and the
source's side conditions
`β ≠ 1` for (c) and `α ≠ 1` for (d), carried both on the subgroup elements and as the equivalent
residue conditions `y ≢ 0 (mod q)`, `x ≢ 0 (mod q)` (bridged by
`inverseExponentInstance_beta_ne_one_iff`, `inverseInstance_alpha_ne_one_iff`). A `Bool`-valued
prediction is the computable question whether the public value is the source's answer. The answer
maps are the concrete group powers `diffieHellmanValue`, `squareValue`, `inverseExponentValue` and
`inverseValue`. A reduction preserving `(p, q, γ)` is a value of
`Ch11.FixedParametersReduction` whose instance bundles `DiffieHellmanInstance.fixedParameters` etc.
are the instances' own `DiscreteLog.DiffieHellmanParameters` (so they record the actual `p`, `q`
and generator `γ`) and whose preservation law requires the subroutine instance to carry the same
three values. The main labeled theorem
`exercise_11_6_4` states the deterministic poly-time equivalence of the four problems; the
companion theorems `exercise_11_6_4_dh_square`, `exercise_11_6_4_dh_inverseExponent` and
`exercise_11_6_4_dh_inverse` state, for each pair, the equivalence together with explicit
parameter-preserving reductions in both directions. Statements only; every proof body is
`:= sorry`.
-/

public section

open Subgroup

namespace DiscreteLog

universe u v w

variable {G : Type u} [CommGroup G]

abbrev GeneratedSubgroup (params : DiffieHellmanParameters G) : Subgroup G :=
  Subgroup.zpowers params.generator

/-- The generator `γ` of the order-`q` subgroup is nontrivial when `1 < q`: were `γ = 1`, the
subgroup `⟨γ⟩ = Subgroup.zpowers γ` would be trivial, contradicting the order equation
`orderOf γ = q` with `q > 1`. The source's `q` is a prime dividing `p - 1`, so `q > 1`; that
hypothesis is stated explicitly because `DiffieHellmanParameters` records no relation between `q`
and `p`. -/
theorem DiffieHellmanParameters.generator_ne_one (params : DiffieHellmanParameters G)
    (hq : 1 < params.q) : params.generator ≠ 1 :=
  sorry

/-- The generator `γ` has order `q`: for canonical residues `x < q`, `γ ^ x = 1` holds exactly
when `x = 0`. This is why the source's `β ≠ 1` is the residue condition `y ≢ 0 (mod q)`. The
nontriviality hypothesis `params.generator ≠ 1` is necessary under `G = ⟨γ⟩`: without it
(`γ = 1`, `q > 1`, as in any bundle with `orderOf 1 = q = 1`) the conclusion fails. It follows
from `DiffieHellmanParameters.generator_ne_one` once `1 < q` is known. -/
theorem DiffieHellmanParameters.generator_pow_eq_one_iff (params : DiffieHellmanParameters G)
    (hgen : params.generator ≠ 1) {x : ℕ} (hx : x < params.q) :
    params.generator ^ x = 1 ↔ x = 0 :=
  sorry

/-- The source's answer to problem (a): the concrete group power `γ ^ (x * y)`. -/
def diffieHellmanValue (params : DiffieHellmanParameters G) (x y : ℕ) : G :=
  params.generator ^ (x * y)

/-- Companion normal form of `diffieHellmanValue`: it is the source's `γ ^ (x * y)`. -/
theorem diffieHellmanValue_def (params : DiffieHellmanParameters G) (x y : ℕ) :
    diffieHellmanValue params x y = params.generator ^ (x * y) :=
  sorry

/-- The source's answer to problem (b): the concrete group power `γ ^ (x * x)`. -/
def squareValue (params : DiffieHellmanParameters G) (x : ℕ) : G :=
  params.generator ^ (x * x)

/-- Companion normal form of `squareValue`: it is the source's `γ ^ (x ^ 2)`. -/
theorem squareValue_def (params : DiffieHellmanParameters G) (x : ℕ) :
    squareValue params x = params.generator ^ (x ^ 2) :=
  sorry

/-- The source's answer to problem (c): the concrete group power `γ ^ (x * y')` with
`y' = y ^ (-1) mod q`, computed as the canonical residue `(y : ZMod q)⁻¹`. When `y` is coprime to
`q` (in particular when `y ≢ 0`), `y'` is the source's inverse of `y` modulo `q`. -/
def inverseExponentValue (params : DiffieHellmanParameters G) (x y : ℕ) : G :=
  params.generator ^ (x * ((y : ZMod params.q)⁻¹).val)

/-- Companion normal form of `inverseExponentValue`: it is the source's `γ ^ (x * y')`. -/
theorem inverseExponentValue_def (params : DiffieHellmanParameters G) (x y : ℕ) :
    inverseExponentValue params x y =
      params.generator ^ (x * ((y : ZMod params.q)⁻¹).val) :=
  sorry

/-- The source's answer to problem (d): the concrete group power `γ ^ x'` with
`x' = x ^ (-1) mod q`, computed as the canonical residue `(x : ZMod q)⁻¹`. When `x` is coprime to
`q` (in particular when `x ≢ 0`), `x'` is the source's inverse of `x` modulo `q`. -/
def inverseValue (params : DiffieHellmanParameters G) (x : ℕ) : G :=
  params.generator ^ ((x : ZMod params.q)⁻¹).val

/-- Companion normal form of `inverseValue`: it is the source's `γ ^ x'`. -/
theorem inverseValue_def (params : DiffieHellmanParameters G) (x : ℕ) :
    inverseValue params x = params.generator ^ ((x : ZMod params.q)⁻¹).val :=
  sorry

/-- The instance of problem (a), the Diffie–Hellman problem at fixed `(p, q, γ)`: subgroup
elements `α = γ ^ x`, `β = γ ^ y` and the public value `target` whose power-preimage is asked
for. The exponents are stored as witnesses of the elements, not handed to a solver. -/
structure DiffieHellmanInstance (G : Type u) [CommGroup G] where
  /-- The fixed parameters `(p, q, γ)`. -/
  params : DiffieHellmanParameters G
  /-- The source's `α`. -/
  alpha : G
  /-- The source's `β`. -/
  beta : G
  /-- The source's `x = log_γ α`. -/
  x : ℕ
  /-- The source's `y = log_γ β`. -/
  y : ℕ
  /-- The canonical residue hypothesis for the exponent `x`: `x < q`. -/
  hx_lt : x < params.q
  /-- The canonical residue hypothesis for the exponent `y`: `y < q`. -/
  hy_lt : y < params.q
  /-- `α = γ ^ x`. -/
  halpha_eq : alpha = params.generator ^ x
  /-- `β = γ ^ y`. -/
  hbeta_eq : beta = params.generator ^ y
  /-- The public value to be computed. -/
  target : G

/-- The answer to problem (a) at the exponents `x = log_γ α`, `y = log_γ β` stored by an instance
of problem (a) is the Diffie–Hellman answer of Definition 11.6.1 for the presentation built from
those same exponents: it equals `γ ^ (x * y)` as recorded by `DiffieHellmanProblem.present`. The
instance's own `(p, q, γ)` and the equation `α = γ ^ x` are exactly the consistency data needed, so
no fairness assumption is invented. -/
theorem diffieHellmanValue_eq_present (I : DiffieHellmanInstance G) :
    diffieHellmanValue I.params I.x I.y =
      DiffieHellmanProblem.present (DiffieHellmanPresentation.ofSecrets I.params I.x I.y) :=
  sorry

/-- The instance of problem (b) at fixed `(p, q, γ)`: a subgroup element `α = γ ^ x` and the
public value `target` whose power-preimage is asked for. -/
structure SquareInstance (G : Type u) [CommGroup G] where
  /-- The fixed parameters `(p, q, γ)`. -/
  params : DiffieHellmanParameters G
  /-- The source's `α`. -/
  alpha : G
  /-- The source's `x = log_γ α`. -/
  x : ℕ
  /-- The canonical residue hypothesis for the exponent `x`: `x < q`. -/
  hx_lt : x < params.q
  /-- `α = γ ^ x`. -/
  halpha_eq : alpha = params.generator ^ x
  /-- The public value to be computed. -/
  target : G

/-- The instance of problem (c) at fixed `(p, q, γ)`: subgroup elements `α = γ ^ x`,
`β = γ ^ y` with `β ≠ 1`, and the public value `target` whose power-preimage is asked for. -/
structure InverseExponentInstance (G : Type u) [CommGroup G] where
  /-- The fixed parameters `(p, q, γ)`. -/
  params : DiffieHellmanParameters G
  /-- The source's `α`. -/
  alpha : G
  /-- The source's `β`. -/
  beta : G
  /-- The source's `x = log_γ α`. -/
  x : ℕ
  /-- The source's `y = log_γ β`. -/
  y : ℕ
  /-- The canonical residue hypothesis for the exponent `x`: `x < q`. -/
  hx_lt : x < params.q
  /-- The canonical residue hypothesis for the exponent `y`: `y < q`. -/
  hy_lt : y < params.q
  /-- The source's side condition `β ≠ 1`, as the residue condition `y ≢ 0 (mod q)`; with
  `y < q` this is equivalent to `y ≠ 0`. -/
  hy_modq : (y : ZMod params.q) ≠ 0
  /-- `α = γ ^ x`. -/
  halpha_eq : alpha = params.generator ^ x
  /-- `β = γ ^ y`. -/
  hbeta_eq : beta = params.generator ^ y
  /-- The source's side condition `β ≠ 1`, restated as `γ ^ y ≠ 1`. -/
  beta_ne_one : beta ≠ 1
  /-- The public value to be computed. -/
  target : G

/-- The instance of problem (d) at fixed `(p, q, γ)`: a subgroup element `α = γ ^ x` with
`α ≠ 1`, and the public value `target` whose power-preimage is asked for. -/
structure InverseInstance (G : Type u) [CommGroup G] where
  /-- The fixed parameters `(p, q, γ)`. -/
  params : DiffieHellmanParameters G
  /-- The source's `α`. -/
  alpha : G
  /-- The source's `x = log_γ α`. -/
  x : ℕ
  /-- The canonical residue hypothesis for the exponent `x`: `x < q`. -/
  hx_lt : x < params.q
  /-- `α = γ ^ x`. -/
  halpha_eq : alpha = params.generator ^ x
  /-- The source's side condition `α ≠ 1`, as the residue condition `x ≢ 0 (mod q)`; with
  `x < q` this is equivalent to `x ≠ 0`. -/
  hx_modq : (x : ZMod params.q) ≠ 0
  /-- The source's side condition `α ≠ 1`, restated as `γ ^ x ≠ 1`. -/
  alpha_ne_one : alpha ≠ 1
  /-- The public value to be computed. -/
  target : G

/-- The computable form of problem (a): given `(p, q, γ)`, `α = γ ^ x`, `β = γ ^ y` and a
proposed value, is it `γ ^ (x * y)`? -/
def diffieHellmanPrediction [DecidableEq G] (I : DiffieHellmanInstance G) : Bool :=
  I.target == diffieHellmanValue I.params I.x I.y

/-- The computable form of problem (b): is the proposed value `γ ^ (x ^ 2)`? -/
def squarePrediction [DecidableEq G] (I : SquareInstance G) : Bool :=
  I.target == squareValue I.params I.x

/-- The computable form of problem (c): is the proposed value `γ ^ (x * y')`, with
`y' = (y : ZMod q)⁻¹` the inverse residue of `y` (the source's `y ^ (-1) mod q`)? -/
def inverseExponentPrediction [DecidableEq G] (I : InverseExponentInstance G) : Bool :=
  I.target == inverseExponentValue I.params I.x I.y

/-- The computable form of problem (d): is the proposed value `γ ^ x'`, with
`x' = (x : ZMod q)⁻¹` the inverse residue of `x` (the source's `x ^ (-1) mod q`)? -/
def inversePrediction [DecidableEq G] (I : InverseInstance G) : Bool :=
  I.target == inverseValue I.params I.x

/-- The decision problem (a) of the exercise, as the `Prop`-valued predicate solved by the
computable prediction: is the target `γ ^ (x * y)`? -/
def isDiffieHellmanInstance (I : DiffieHellmanInstance G) : Prop :=
  I.target = diffieHellmanValue I.params I.x I.y

/-- The decision problem (b) of the exercise: is the target `γ ^ (x ^ 2)`? -/
def isSquareInstance (I : SquareInstance G) : Prop :=
  I.target = squareValue I.params I.x

/-- The decision problem (c) of the exercise: is the target the source's `γ ^ (x * y')`, with
`y' = y ^ (-1) mod q` the inverse residue of `y` (taken in `ZMod q`, where the instance condition
`hy_modq` makes `y` invertible)? -/
def isInverseExponentInstance (I : InverseExponentInstance G) : Prop :=
  I.target = inverseExponentValue I.params I.x I.y

/-- The decision problem (d) of the exercise: is the target the source's `γ ^ x'`, with
`x' = x ^ (-1) mod q` (taken in `ZMod q`, where the instance condition `hx_modq` makes `x`
invertible)? -/
def isInverseInstance (I : InverseInstance G) : Prop :=
  I.target = inverseValue I.params I.x

/-- Problem (a) as a predicate over the instance type, so that the ambient group is a binder of the
predicate itself and `Ch11.DeterministicPolyTimeEquivalent` can consume it directly. -/
def IsDiffieHellmanInstance (G : Type u) [CommGroup G] (I : DiffieHellmanInstance G) : Prop :=
  isDiffieHellmanInstance I

/-- Problem (b) as a predicate over the instance type. -/
def IsSquareInstance (G : Type u) [CommGroup G] (I : SquareInstance G) : Prop :=
  isSquareInstance I

/-- Problem (c) as a predicate over the instance type. -/
def IsInverseExponentInstance (G : Type u) [CommGroup G] (I : InverseExponentInstance G) : Prop :=
  isInverseExponentInstance I

/-- Problem (d) as a predicate over the instance type. -/
def IsInverseInstance (G : Type u) [CommGroup G] (I : InverseInstance G) : Prop :=
  isInverseInstance I

/-- The input length of an instance of problem (a): the binary sizes of `γ`, `α`, `β` and the
proposed value, as in the polynomial-time model of `Ch11.DeterministicPolyTimeReducible`. -/
def diffieHellmanLength (I : DiffieHellmanInstance G) : ℕ :=
  Nat.size (sizeOf I.params.generator) + Nat.size (sizeOf I.alpha) +
    Nat.size (sizeOf I.beta) + Nat.size (sizeOf I.target)

/-- The input length of an instance of problem (b): the binary sizes of `γ`, `α` and the
proposed value. -/
def squareLength (I : SquareInstance G) : ℕ :=
  Nat.size (sizeOf I.params.generator) + Nat.size (sizeOf I.alpha) + Nat.size (sizeOf I.target)

/-- The input length of an instance of problem (c): the binary sizes of `γ`, `α`, `β` and the
proposed value. -/
def inverseExponentLength (I : InverseExponentInstance G) : ℕ :=
  Nat.size (sizeOf I.params.generator) + Nat.size (sizeOf I.alpha) +
    Nat.size (sizeOf I.beta) + Nat.size (sizeOf I.target)

/-- The input length of an instance of problem (d): the binary sizes of `γ`, `α` and the
proposed value. -/
def inverseLength (I : InverseInstance G) : ℕ :=
  Nat.size (sizeOf I.params.generator) + Nat.size (sizeOf I.alpha) + Nat.size (sizeOf I.target)

/-- The computable prediction decides problem (a). -/
theorem diffieHellmanPrediction_iff [DecidableEq G] (I : DiffieHellmanInstance G) :
    diffieHellmanPrediction I = true ↔ isDiffieHellmanInstance I :=
  sorry

/-- The computable prediction decides problem (b). -/
theorem squarePrediction_iff [DecidableEq G] (I : SquareInstance G) :
    squarePrediction I = true ↔ isSquareInstance I :=
  sorry

/-- The computable prediction decides problem (c). -/
theorem inverseExponentPrediction_iff [DecidableEq G] (I : InverseExponentInstance G) :
    inverseExponentPrediction I = true ↔ isInverseExponentInstance I :=
  sorry

/-- The computable prediction decides problem (d). -/
theorem inversePrediction_iff [DecidableEq G] (I : InverseInstance G) :
    inversePrediction I = true ↔ isInverseInstance I :=
  sorry

/-- The source's `α` lies in the subgroup `⟨γ⟩`: it is the power `γ ^ x`. -/
theorem DiffieHellmanInstance.alpha_mem (I : DiffieHellmanInstance G) :
    I.alpha ∈ GeneratedSubgroup I.params :=
  sorry

/-- The source's `β` lies in the subgroup `⟨γ⟩`: it is the power `γ ^ y`. -/
theorem DiffieHellmanInstance.beta_mem (I : DiffieHellmanInstance G) :
    I.beta ∈ GeneratedSubgroup I.params :=
  sorry

/-- The source's `α` lies in the subgroup `⟨γ⟩`: it is the power `γ ^ x`. -/
theorem SquareInstance.alpha_mem (I : SquareInstance G) :
    I.alpha ∈ GeneratedSubgroup I.params :=
  sorry

/-- The source's `α` lies in the subgroup `⟨γ⟩`: it is the power `γ ^ x`. -/
theorem InverseExponentInstance.alpha_mem (I : InverseExponentInstance G) :
    I.alpha ∈ GeneratedSubgroup I.params :=
  sorry

/-- The source's `β` lies in the subgroup `⟨γ⟩`: it is the power `γ ^ y`. -/
theorem InverseExponentInstance.beta_mem (I : InverseExponentInstance G) :
    I.beta ∈ GeneratedSubgroup I.params :=
  sorry

/-- The source's `α` lies in the subgroup `⟨γ⟩`: it is the power `γ ^ x`. -/
theorem InverseInstance.alpha_mem (I : InverseInstance G) :
    I.alpha ∈ GeneratedSubgroup I.params :=
  sorry

/-- The correct answer to problem (a) on an instance: `γ ^ (x * y)`. -/
def DiffieHellmanInstance.answer (I : DiffieHellmanInstance G) : G :=
  diffieHellmanValue I.params I.x I.y

/-- The answer map of problem (a) is the source's `γ ^ (x * y)`. -/
theorem DiffieHellmanInstance.answer_def (I : DiffieHellmanInstance G) :
    I.answer = I.params.generator ^ (I.x * I.y) :=
  sorry

/-- The correct answer to problem (b) on an instance: `γ ^ (x ^ 2)`. -/
def SquareInstance.answer (I : SquareInstance G) : G :=
  squareValue I.params I.x

/-- The answer map of problem (b) is the source's `γ ^ (x ^ 2)`. -/
theorem SquareInstance.answer_def (I : SquareInstance G) :
    I.answer = I.params.generator ^ (I.x ^ 2) :=
  sorry

/-- The correct answer to problem (c) on an instance: `γ ^ (x * y')` with the canonical inverse
residue `y' = (y : ZMod q)⁻¹`; the instance hypothesis `hy_modq` makes `y` invertible. -/
def InverseExponentInstance.answer (I : InverseExponentInstance G) : G :=
  inverseExponentValue I.params I.x I.y

/-- The correct answer to problem (d) on an instance: `γ ^ x'` with the canonical inverse residue
`x' = (x : ZMod q)⁻¹`; the instance hypothesis `hx_modq` makes `x` invertible. -/
def InverseInstance.answer (I : InverseInstance G) : G :=
  inverseValue I.params I.x

/-- The correct answer to problem (c) is the source's `γ ^ (x * y')`. -/
theorem InverseExponentInstance.answer_def (I : InverseExponentInstance G) :
    I.answer = I.params.generator ^ (I.x * ((I.y : ZMod I.params.q)⁻¹).val) :=
  sorry

/-- The correct answer to problem (d) is the source's `γ ^ x'`. -/
theorem InverseInstance.answer_def (I : InverseInstance G) :
    I.answer = I.params.generator ^ ((I.x : ZMod I.params.q)⁻¹).val :=
  sorry

/-- The fixed data `(p, q, γ)` of an instance of problem (a): the instance's own parameter bundle,
including the actual generator `γ`. -/
def DiffieHellmanInstance.fixedParameters (I : DiffieHellmanInstance G) :
    DiffieHellmanParameters G :=
  I.params

/-- The fixed data `(p, q, γ)` of an instance of problem (b): the instance's own parameter bundle,
including the actual generator `γ`. -/
def SquareInstance.fixedParameters (I : SquareInstance G) : DiffieHellmanParameters G :=
  I.params

/-- The fixed data `(p, q, γ)` of an instance of problem (c): the instance's own parameter bundle,
including the actual generator `γ`. -/
def InverseExponentInstance.fixedParameters (I : InverseExponentInstance G) :
    DiffieHellmanParameters G :=
  I.params

/-- The fixed data `(p, q, γ)` of an instance of problem (d): the instance's own parameter bundle,
including the actual generator `γ`. -/
def InverseInstance.fixedParameters (I : InverseInstance G) : DiffieHellmanParameters G :=
  I.params

/-- Exponents agreeing modulo the subgroup order give the same group power: this is what makes
the answers invariant under the exponent residues modulo `q`. -/
theorem generator_pow_eq_of_modEq (params : DiffieHellmanParameters G) {a b : ℕ}
    (h : a ≡ b [MOD params.q]) : params.generator ^ a = params.generator ^ b :=
  sorry

/-- The source's side condition `y ≢ 0 (mod q)` for problem (c), read as `β = γ ^ y ≠ 1`: for
canonical residues `y < q` the two conditions agree. -/
theorem inverseExponentInstance_beta_ne_one_iff (I : InverseExponentInstance G) :
    I.beta ≠ 1 ↔ (I.y : ZMod I.params.q) ≠ 0 :=
  sorry

/-- The source's side condition `x ≢ 0 (mod q)` for problem (d), read as `α = γ ^ x ≠ 1`: for
canonical residues `x < q` the two conditions agree. -/
theorem inverseInstance_alpha_ne_one_iff (I : InverseInstance G) :
    I.alpha ≠ 1 ↔ (I.x : ZMod I.params.q) ≠ 0 :=
  sorry

/-- Exercise 11.6.4 (source Exercise 11.10), part (a) ↔ (b): the Diffie–Hellman problem and the
squaring problem on `G = ⟨γ⟩` are deterministic poly-time equivalent, and both directions are
realized by reductions whose subroutine instances carry the same fixed data `(p, q, γ)`, as stated
by `Ch11.FixedParametersReduction.data_preserved`. -/
theorem exercise_11_6_4_dh_square :
    Ch11.DeterministicPolyTimeEquivalent (IsDiffieHellmanInstance G) (IsSquareInstance G)
        diffieHellmanLength squareLength ∧
      Ch11.FixedParametersEquivalent (IsDiffieHellmanInstance G) (IsSquareInstance G)
        diffieHellmanLength squareLength
        DiffieHellmanInstance.fixedParameters SquareInstance.fixedParameters :=
  sorry

/-- Exercise 11.6.4 (source Exercise 11.10), part (a) ↔ (c): the Diffie–Hellman problem and the
inverse-exponent problem (`β ≠ 1`, answer `γ ^ (x * y')` with `y' = y⁻¹ mod q`) are deterministic
poly-time equivalent, with reductions in both directions that pass on the same `p`, `q` and
generator `γ` to the subroutine. -/
theorem exercise_11_6_4_dh_inverseExponent :
    Ch11.DeterministicPolyTimeEquivalent (IsDiffieHellmanInstance G)
        (IsInverseExponentInstance G) diffieHellmanLength inverseExponentLength ∧
      Ch11.FixedParametersEquivalent (IsDiffieHellmanInstance G) (IsInverseExponentInstance G)
        diffieHellmanLength inverseExponentLength DiffieHellmanInstance.fixedParameters
          InverseExponentInstance.fixedParameters :=
  sorry

/-- Exercise 11.6.4 (source Exercise 11.10), part (a) ↔ (d): the Diffie–Hellman problem and the
inverse problem (`α ≠ 1`, answer `γ ^ x'` with `x' = x⁻¹ mod q`) are deterministic poly-time
equivalent, with reductions in both directions that pass on the same `p`, `q` and generator `γ` to
the subroutine. -/
theorem exercise_11_6_4_dh_inverse :
    Ch11.DeterministicPolyTimeEquivalent (IsDiffieHellmanInstance G) (IsInverseInstance G)
        diffieHellmanLength inverseLength ∧
      Ch11.FixedParametersEquivalent (IsDiffieHellmanInstance G) (IsInverseInstance G)
        diffieHellmanLength inverseLength DiffieHellmanInstance.fixedParameters
          InverseInstance.fixedParameters :=
  sorry

/-- Exercise 11.6.4 (source Exercise 11.10). The four problems of the §11.3 subgroup `G = ⟨γ⟩`
of order `q` are deterministic poly-time equivalent: problem (a) (the Diffie–Hellman problem),
problem (b) (`γ ^ (x ^ 2)` from `α = γ ^ x`), problem (c) (`γ ^ (x * y')` from `α`, `β` with
`β ≠ 1` and `y' = y ^ (-1) mod q`) and problem (d) (`γ ^ x'` from `α ≠ 1` with
`x' = x ^ (-1) mod q`). The equivalence is realized by deterministic poly-time reductions in
both directions between (a) and each of (b), (c), (d), and these reductions preserve the values of
`p`, `q` and `γ`: a reduction on the fixed data `(p, q, γ)` passes an instance carrying the same
`p`, `q` and `γ` to the subroutine, as expressed by `Ch11.FixedParametersEquivalent`,
`Ch11.FixedParametersReduction` and `Ch11.FixedParametersReduction.data_preserved`. Those
parameter-preserving reductions are stated by the companion theorems
`exercise_11_6_4_dh_square`, `exercise_11_6_4_dh_inverseExponent` and
`exercise_11_6_4_dh_inverse`. -/
theorem exercise_11_6_4 :
    Ch11.DeterministicPolyTimeEquivalent (IsDiffieHellmanInstance G) (IsSquareInstance G)
        diffieHellmanLength squareLength ∧
      Ch11.DeterministicPolyTimeEquivalent (IsDiffieHellmanInstance G)
        (IsInverseExponentInstance G) diffieHellmanLength inverseExponentLength ∧
      Ch11.DeterministicPolyTimeEquivalent (IsDiffieHellmanInstance G) (IsInverseInstance G)
        diffieHellmanLength inverseLength :=
  sorry

end DiscreteLog

end

@[expose] public section
namespace AntStatements.Ch11

inductive DHSearchTask
  | shared | square | quotient | reciprocal
  deriving DecidableEq

/-- The first three input integers are p, q and the residue of γ. Every
valid subroutine input therefore has the same three public parameters. -/
noncomputable def dhSearchTask (task : DHSearchTask) (p q : ℕ) (γ : (ZMod p)ˣ)
    (input output : List ℤ) : Prop :=
  let header := [(p : ℤ), (q : ℤ), ((γ : ZMod p).val : ℤ)]
  let encodePower := fun x : ZMod q => [(((γ ^ x.val : (ZMod p)ˣ) : ZMod p).val : ℤ)]
  match task with
  | .shared =>
      ∃ x y : ZMod q, input = header ++ encodePower x ++ encodePower y ∧
        output = encodePower (x*y)
  | .square =>
      ∃ x : ZMod q, input = header ++ encodePower x ∧ output = encodePower (x^2)
  | .quotient =>
      ∃ x y : ZMod q, y ≠ 0 ∧ input = header ++ encodePower x ++ encodePower y ∧
        output = encodePower (x*y⁻¹)
  | .reciprocal =>
      ∃ x : ZMod q, x ≠ 0 ∧ input = header ++ encodePower x ∧ output = encodePower x⁻¹

/-- Printed Exercise 11.10, all ordered pairs of the four search problems,
with a single deterministic program for each pair over all public parameters. -/
theorem exercise_11_6_4_actual_reductions (A B : DHSearchTask) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ,
      ∀ (p q : ℕ) (γ : (ZMod p)ˣ), p.Prime → q.Prime → q ∣ p-1 → orderOf γ = q →
        SourceDeterministicReductionWith program
          (dhSearchTask A p q γ) (dhSearchTask B p q γ) C d K e :=
  sorry

end AntStatements.Ch11
end
