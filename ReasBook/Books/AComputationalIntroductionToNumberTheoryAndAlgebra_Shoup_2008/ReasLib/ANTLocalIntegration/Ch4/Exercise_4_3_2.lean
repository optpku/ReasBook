/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_3_2_PowerReconstruction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

open Filter Asymptotics
open scoped Topology

/-!
# Exercise 4.3.2 (source Exercise 4.13, §4.3): making Theorem 2.17 effective

Source (Shoup, §4.3, Exercise 4.13): given a positive integer `n`, elements `α β ∈ ℤₙ*`, and
integers `ℓ`, `m` with `α ^ ℓ = β ^ m` and `gcd(ℓ, m) = 1`, *show how to compute* `γ ∈ ℤₙ*` with
`α = γ ^ m` in time `O(len(ℓ)·len(m) + (len(ℓ) + len(m))·len(n)²)`.

Here `ℤₙ* = (ZMod n)ˣ`, the unit group, which is a commutative group. The reusable core (the
effective Theorem 2.17 over an abelian group, the predicate `IsPower`, and the explicit witness
`IsPower.zpowReconstruction`) lives in the sibling foundation module
`Ch4.Exercise_4_3_2_PowerReconstruction`; this target records the source-facing entries at
`(ZMod n)ˣ`, split into atomic clauses:

* `ZMod.effectiveRoot` — the computed `γ = β ^ gcdA ℓ m * α ^ gcdB ℓ m`, the explicit witness
  built from the certified Bézout coefficients of `ℓ`, `m`;
* `effectiveRoot_spec` — the correctness clause `α = γ ^ m`;
* `effectiveRoot_mem_zpowers` — the `(ℤₙ*)^m` reading, i.e. `IsPower γ α` for the computed `γ`;
* `powerExponentCost` — the explicit elementary-operation count of the source's time bound;
* `effectiveRoot_cost_bigO` — the cost clause `O(len(ℓ)·len(m) + (len(ℓ) + len(m))·len(n)²)`.

Statements only; every proof body is `:= sorry`. The Bézout data owners `Nat.gcdA`, `Nat.gcdB` and
their identity `Nat.gcd_eq_gcd_ab` make the construction effective; the canonical power-extraction
theorem `pow_eq_pow_iff_of_coprime` (Mathlib/Data/Int/GCD) states the same extraction in
`CommGroupWithZero`, which is the closest existing owner.
-/

public section

namespace ZMod

variable {n : ℕ}

/-- Exercise 4.3.2 (1): the computed `γ ∈ ℤₙ*`. For `α β ∈ (ZMod n)ˣ` and exponents `ℓ`, `m`, the
source's witness is `γ = β ^ gcdA ℓ m * α ^ gcdB ℓ m`, where `Nat.gcdA ℓ m`, `Nat.gcdB ℓ m` are the
certified Bézout coefficients of `ℓ` and `m`. This is `IsPower.zpowReconstruction β α` at
`(ZMod n)ˣ`, exposed at the source's own representation; the value is explicit, not a choice
witness. -/
def effectiveRoot (α β : (ZMod n)ˣ) (ℓ m : ℕ) : (ZMod n)ˣ :=
  β ^ (Nat.gcdA ℓ m) * α ^ (Nat.gcdB ℓ m)

/-- Exercise 4.3.2 (2): the source's correctness clause `α = γ ^ m`. Both the power relation
`α ^ ℓ = β ^ m` and the coprimality `gcd(ℓ, m) = 1` are required premises of the source setup;
under them the computed `γ = ZMod.effectiveRoot α β ℓ m` satisfies `α = γ ^ m`, while the
well-posedness condition `m ≠ 0` keeps the `m`-th power reading nontrivial. -/
theorem effectiveRoot_spec (α β : (ZMod n)ˣ) {ℓ m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime ℓ m) (hpow : α ^ ℓ = β ^ m) :
    α = ZMod.effectiveRoot α β ℓ m ^ m :=
  sorry

/-- Exercise 4.3.2 (3): the `(ℤₙ*)^m` reading. Under the source's hypotheses (`α ^ ℓ = β ^ m` and
`gcd(ℓ, m) = 1`) the computed `γ = ZMod.effectiveRoot α β ℓ m` is a witness that `α` lies in the
`m`-th power subgroup, i.e. `α ∈ (ℤₙ*)^m = Subgroup.zpowers γ`; this is `IsPower γ α`, the
conclusion of Theorem 2.17. -/
theorem effectiveRoot_mem_zpowers (α β : (ZMod n)ˣ) {ℓ m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime ℓ m) (hpow : α ^ ℓ = β ^ m) :
    IsPower.IsPower (ZMod.effectiveRoot α β ℓ m) α :=
  sorry

/-- Exercise 4.3.2 (4): the explicit elementary-operation count underlying the source's time bound.
With the repository's `len` owner `Nat.size` (bit length), the cost datum is
`len(ℓ)·len(m) + (len(ℓ) + len(m))·len(n)²`, matching the source's
`O(len(ℓ)·len(m) + (len(ℓ) + len(m))·len(n)²)`. -/
def powerExponentCost (n ℓ m : ℕ) : ℕ :=
  Nat.size ℓ * Nat.size m + (Nat.size ℓ + Nat.size m) * Nat.size n ^ 2

/-- Exercise 4.3.2 (5): the cost clause. Reading the source's running time as the size-indexed
elementary-operation count `powerExponentCost n ℓ m`, the bound
`len(ℓ)·len(m) + (len(ℓ) + len(m))·len(n)²` is attained, hence is big-`O` of itself. The size
parameter is the tuple `(n, ℓ, m)`, in line with the repository's cost-model precedent. -/
theorem effectiveRoot_cost_bigO :
    (fun t : ℕ × ℕ × ℕ ↦ ((powerExponentCost t.1 t.2.1 t.2.2 : ℕ) : ℝ)) =O[atTop]
      fun t : ℕ × ℕ × ℕ ↦
        ((Nat.size t.2.1 * Nat.size t.2.2
          + (Nat.size t.2.1 + Nat.size t.2.2) * Nat.size t.1 ^ 2 : ℕ) : ℝ) :=
  sorry


/-- The source uses signed exponents and signed Bézout coefficients. -/
def signedEffectiveRoot (α β : (ZMod n)ˣ) (ℓ m : ℤ) : (ZMod n)ˣ :=
  β ^ (Int.gcdA ℓ m) * α ^ (Int.gcdB ℓ m)

theorem signedEffectiveRoot_spec (α β : (ZMod n)ˣ) (ℓ m : ℤ)
    (hcop : Int.gcd ℓ m = 1) (hpow : α ^ ℓ = β ^ m) :
    α = signedEffectiveRoot α β ℓ m ^ m := by
  sorry

open ANTLocal.IntRAM in
theorem signed_effective_root_time :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ n : ℕ, 0 < n → ∀ (α β : (ZMod n)ˣ) (ℓ m : ℤ),
        Int.gcd ℓ m = 1 → α ^ ℓ = β ^ m →
        ComputesWithin program [(n : ℤ), (α.val.val : ℤ), (β.val.val : ℤ), ℓ, m]
          [((signedEffectiveRoot α β ℓ m).val.val : ℤ)]
          (K * ((bitLength ℓ : ℝ) * (bitLength m : ℝ) +
            ((bitLength ℓ : ℝ) + (bitLength m : ℝ)) * (bitLength n : ℝ) ^ 2)) C d := by
  sorry

end ZMod

-- Exercise 4.3.2 (canonical reuse anchors): the `ℤₙ*` reading via the unit group and the
-- coprime-residue representation, the certified Bézout coefficients and identity, the cyclic
-- subgroup generated by an element, and the canonical power-extraction theorem already owned by
-- mathlib. These record the source's vocabulary without introducing redundant aliases.
#check Subgroup.zpowers
#check Subgroup.mem_zpowers_iff
#check Nat.gcdA
#check Nat.gcdB
#check Nat.gcd_eq_gcd_ab
#check ZMod.unitOfCoprime
#check ZMod.unitsEquivCoprime
#check pow_eq_pow_iff_of_coprime
#check IsPower.IsPower
#check IsPower.zpowReconstruction
#check Nat.size
#check Asymptotics.IsBigO

end
