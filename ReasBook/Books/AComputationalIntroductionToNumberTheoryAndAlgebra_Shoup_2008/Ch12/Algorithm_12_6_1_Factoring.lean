/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_4_2_RelationFinder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# The square-root-to-factoring step of Algorithm 12.6.1

Source (Shoup, §12.5.3, Algorithm 12.6.1). For `n = p * q` with `p, q` distinct odd primes and a
deterministic modular square-root algorithm `A` that is sound on every square unit, one samples a
nonzero residue `β ∈ Z⁺ₙ`, computes `d = gcd(rep β, n)` and outputs `d` when `1 < d`; otherwise,
with `α = β²`, it computes `β' = A α`, fails when `β = ±β'`, and otherwise outputs
`gcd(rep (β - β'), n)`.

This module owns the reusable primitives: the square-unit subgroup `UnitSquare` (the source's
`(Z⁺ₙ)²`), the explicit deterministic oracle `SquareRootOracle` with its soundness predicate, the
canonical representative `rep` and the sampled gcd, the unit reduction `unitReduction` that views a
nonzero residue as a unit, the output type `SquareRootStep`, the concrete branch function
`squareRootStep`, and the failure predicate `failureEvent`.

All algorithm data (`Nat.gcd`, `ZMod.val`, the branch result) is explicit; only `Prop`-valued
correctness and law obligations are deferred with `sorry`.
-/

public section

namespace Ch12

namespace Algorithm

/-- The source's `(Z⁺ₙ)²`, the subgroup of squares of the unit group `(ZMod n)ˣ`, as owned by
`Ch10.squareUnits n`; membership is characterized by `mem_unitSquare`. -/
noncomputable abbrev UnitSquare (n : ℕ) : Subgroup (ZMod n)ˣ := Ch10.squareUnits n

/-- The canonical-name bridge `UnitSquare n = Subgroup.square (ZMod n)ˣ`, the mathlib owner of the
squares of a group. -/
theorem UnitSquare_eq_square (n : ℕ) : UnitSquare n = Subgroup.square (ZMod n)ˣ :=
  sorry

/-- Membership bridge: `x ∈ UnitSquare n`, i.e. `x` is a square unit, iff `IsSquare x`. -/
theorem mem_unitSquare (n : ℕ) (x : (ZMod n)ˣ) : x ∈ UnitSquare n ↔ IsSquare x :=
  Ch10.mem_squareUnits n x

/-- The source's deterministic subroutine `A(n, ·)`: for every `n`, a fixed map on the unit group
`(ZMod n)ˣ`, required to be sound on squares by `SquareRootOracle.soundOnSquares`. -/
abbrev SquareRootOracle (n : ℕ) : Type := (ZMod n)ˣ → (ZMod n)ˣ

/-- Soundness of the source's oracle: for every `α ∈ (Z⁺ₙ)²`, `A(n, α)` outputs a square root of
`α`, i.e. `A n α ^ 2 = α`. -/
def SquareRootOracle.soundOnSquares {n : ℕ} (A : SquareRootOracle n) : Prop :=
  ∀ α : UnitSquare n, (A α) ^ 2 = α

/-- Unfolding of `SquareRootOracle.soundOnSquares`. -/
theorem SquareRootOracle.soundOnSquares_iff {n : ℕ} (A : SquareRootOracle n) :
    A.soundOnSquares ↔ ∀ α : UnitSquare n, (A α) ^ 2 = α :=
  Iff.rfl

/-- The soundness law of the oracle applied to a square unit. -/
theorem SquareRootOracle.apply_square {n : ℕ} (A : SquareRootOracle n)
    (hA : A.soundOnSquares) (α : UnitSquare n) : (A α) ^ 2 = α :=
  hA α

/-- Soundness of the oracle on the square of a unit `β`, i.e. `A (β²)` is a square root of `β²`. -/
theorem SquareRootOracle.apply_squared {n : ℕ} (A : SquareRootOracle n) (hA : A.soundOnSquares)
    (β : (ZMod n)ˣ) : (A (β ^ 2)) ^ 2 = β ^ 2 :=
  hA ⟨β ^ 2, (mem_unitSquare n _).mpr ⟨β, by rw [pow_two]⟩⟩

/-- The canonical representative `rep(β) = ZMod.val β` of a residue modulo `n`. -/
def rep (n : ℕ) (β : ZMod n) : ℕ :=
  β.val

/-- The candidate divisor `d = gcd(rep β, n)` computed on an (arbitrary) residue `β`. -/
def sampledGcd (n : ℕ) (β : ZMod n) : ℕ :=
  Nat.gcd (rep n β) n

/-- The candidate divisor `gcd(rep β, n)` divides `n`. -/
theorem sampledGcd_dvd (n : ℕ) (β : ZMod n) : sampledGcd n β ∣ n :=
  Nat.gcd_dvd_right _ _

/-- The source's unit view of a nonzero residue: `β ∈ Z⁺ₙ` is viewed as a unit of `(ZMod n)ˣ`.
For a residue coprime to `n` this is the unit `ZMod.unitOfCoprime β.val`; on a residue that is not
coprime to `n` the function returns the unit `1` (a junk value that is never consulted by the
branch function, which first outputs `gcd rep β n` when `1 < gcd rep β n`). -/
noncomputable def unitReduction (n : ℕ) (β : ZMod n) : (ZMod n)ˣ :=
  if h : β.val.Coprime n then ZMod.unitOfCoprime β.val h else 1

/-- On a residue coprime to `n`, the unit reduction is the canonical unit `unitOfCoprime β.val`. -/
theorem unitReduction_of_coprime (n : ℕ) {β : ZMod n} (h : β.val.Coprime n) :
    unitReduction n β = ZMod.unitOfCoprime β.val h :=
  dif_pos h

/-- On a residue coprime to `n` (in particular on a unit), the underlying residue of the unit
reduction is `β` itself. -/
theorem unitReduction_val_of_coprime {n : ℕ} (hn : n ≠ 0) {β : ZMod n}
    (h : β.val.Coprime n) : ((unitReduction n β : (ZMod n)ˣ) : ZMod n) = β :=
  sorry

/-- On a nonzero residue, the unit reduction has underlying residue `β`. -/
theorem unitReduction_val_of_ne_zero {n : ℕ} (hn : n ≠ 0) {β : ZMod n} (h : β ≠ 0) :
    ((unitReduction n β : (ZMod n)ˣ) : ZMod n) = β :=
  sorry

/-- On the residue `0`, the unit reduction takes the junk value `1`. -/
theorem unitReduction_zero (n : ℕ) : unitReduction n 0 = 1 :=
  sorry

/-- `IsUnit β` is exactly `β ≠ 0` in `ZMod n` (for `n ≠ 0`), so the source's sample space `Z⁺ₙ`
is precisely the unit group `(Z*ₙ)`. -/
theorem isUnit_iff_ne_zero {n : ℕ} (hn : n ≠ 0) (β : ZMod n) : IsUnit β ↔ β ≠ 0 :=
  sorry

/-- The source's first branch on a sample `β ∈ Z⁺ₙ`: if `1 < gcd(rep β, n)`, that `gcd` is a
nontrivial proper divisor of `n`. -/
theorem sampledGcd_nontrivial {n : ℕ} {β : ZMod n} (h1 : 1 < sampledGcd n β)
    (h2 : sampledGcd n β < n) :
    1 < sampledGcd n β ∧ sampledGcd n β < n ∧ sampledGcd n β ∣ n :=
  ⟨h1, h2, sampledGcd_dvd n β⟩

/-- The output of one run of the algorithm: the candidate divisor `d`, or `"failure"`. -/
inductive SquareRootStep (n : ℕ) : Type
  /-- The algorithm outputs the candidate divisor `d`. -/
  | factor (d : ℕ) : SquareRootStep n
  /-- The algorithm outputs `"failure"`. -/
  | failure : SquareRootStep n
  deriving DecidableEq, Repr

/-- Every output of one run is a candidate divisor or failure. -/
theorem SquareRootStep.eq_factor_or_failure {n : ℕ} (s : SquareRootStep n) :
    (∃ d : ℕ, s = .factor d) ∨ s = .failure :=
  match s with
  | .factor d => Or.inl ⟨d, rfl⟩
  | .failure => Or.inr rfl

/-- The candidate-divisor constructor is injective. -/
theorem SquareRootStep.factor_injective (n : ℕ) :
    Function.Injective (SquareRootStep.factor (n := n)) :=
  fun _ _ h ↦ SquareRootStep.factor.inj h

/-- The source algorithm's single-run branch function: on a sample `β : ZMod n`, fail on `β = 0`,
otherwise output `d = gcd(rep β, n)` when `1 < d`, and otherwise view `β` as the unit
`u := unitReduction n β`, put `α = u²`, `β' = A n α`, fail when `β' = ±β`, and otherwise output
`gcd(rep (β - β'), n)`. -/
noncomputable def squareRootStep (n : ℕ) (A : SquareRootOracle n) (β : ZMod n) :
    SquareRootStep n :=
  if β = 0 then .failure
  else if 1 < sampledGcd n β then .factor (sampledGcd n β)
  else
    let u := unitReduction n β
    let β' := A (u ^ 2)
    if β' = u ∨ β' = -u then .failure
    else .factor (sampledGcd n (β - (β' : ZMod n)))

/-- The `gcd` branch of the algorithm: a nonzero sample with `1 < gcd(rep β, n)` is output as
`gcd(rep β, n)`. -/
theorem squareRootStep_gcd (n : ℕ) (A : SquareRootOracle n) {β : ZMod n} (h0 : β ≠ 0)
    (hd : 1 < sampledGcd n β) :
    squareRootStep n A β = .factor (sampledGcd n β) :=
  sorry

/-- The zero sample yields failure. -/
theorem squareRootStep_zero (n : ℕ) (A : SquareRootOracle n) :
    squareRootStep n A 0 = .failure :=
  sorry

/-- On a unit sample `β ∈ Z*ₙ` (where `gcd(rep β, n) = 1`), the branch function outputs exactly the
source's formula: `β' = A (β²)`, failure when `β' = ±β`, and `gcd(rep (β - β'), n)` otherwise. -/
theorem squareRootStep_unit_eq {n : ℕ} (A : SquareRootOracle n) (β : (ZMod n)ˣ) :
    squareRootStep n A (β : ZMod n)
      = let β' : (ZMod n)ˣ := A (β ^ 2)
        if β' = β ∨ β' = -β then .failure
        else .factor (sampledGcd n ((β : ZMod n) - (β' : ZMod n))) :=
  sorry

/-- The failure event `F`: under uniform sampling of `β ∈ Z⁺ₙ`, the run outputs `"failure"`. -/
def failureEvent (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ) : Prop :=
  squareRootStep n A (β : ZMod n) = .failure

/-- Decidability of the failure event, by decidability of the (finite) output type. -/
noncomputable instance failureEvent_decidable (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ) :
    Decidable (failureEvent n A β) :=
  inferInstanceAs (Decidable (squareRootStep n A (β : ZMod n) = .failure))

/-- Membership in the failure event is exactly the failure output of the algorithm. -/
theorem failureEvent_iff (n : ℕ) (A : SquareRootOracle n) (β : (ZMod n)ˣ) :
    failureEvent n A β ↔ squareRootStep n A (β : ZMod n) = .failure :=
  Iff.rfl

end Algorithm

end Ch12
