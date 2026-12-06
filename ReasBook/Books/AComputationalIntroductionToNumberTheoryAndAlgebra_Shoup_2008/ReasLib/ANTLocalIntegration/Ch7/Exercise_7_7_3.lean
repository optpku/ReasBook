/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Exercise 7.7.3: the subgroup of `n`-th powers in `ℤₙ²*` and the structure of `ℤₙ²*`

Shoup, §7.5 "The structure of `ℤₙ*`", Exercise 7.71 (carried under this item's label
`Exercise 7.7.3`): let `n = pq`, where `p` and `q` are distinct primes such that `p ∤ (q - 1)` and
`q ∤ (p - 1)`.

* (a) the map `ℤₙ* → (ℤₙ²*)ⁿ`, `[a]ₙ ↦ [a ^ n]ₙ²`, is a group isomorphism (in particular it is
  unambiguously defined);
* (b) with `α := [1 + n]ₙ² ∈ ℤₙ²*`, one has `α ^ k = [1 + k n]ₙ²` for every non-negative integer `k`;
  hence `α` has multiplicative order `n`, and the identity holds for all integers `k` as well;
* (c) the map `ℤₙ × ℤₙ* → ℤₙ²*`, `([k]ₙ, [a]ₙ) ↦ [(1 + k n) a ^ n]ₙ²`, is a group isomorphism.

Translation: the source's unit groups `ℤₙ*`, `ℤₙ²*` are mathlib's `(ZMod n)ˣ`, `(ZMod (n ^ 2))ˣ`;
the source's map `[a]ₙ ↦ [a ^ n]ₙ²` is realized by lifting the unit `a` to the unit `unitLift n a`
of `ZMod (n ^ 2)` (the representative lift `ZMod.unitOfCoprime`) and then taking its `n`-th power,
which is the bundled monoid homomorphism `powUnitHom n`. The source's `α = [1 + n]ₙ²` is the bundled
unit `alpha n`. All the maps and elements the source specifies are exposed as explicit (non-`Prop`)
data; only the homomorphism/isomorphism/order laws are deferred with `:= sorry`.

The five independent clauses are stated as the atomic theorems `exercise_7_7_3_powUnit_bijective`
(a), `exercise_7_7_3_alpha_pow_nat` (b, non-negative powers), `exercise_7_7_3_alpha_orderOf`
(b, order), `exercise_7_7_3_alpha_zpow` (b, all integer powers) and `exercise_7_7_3_decomp_bijective`
(c), with the companion `_apply`/`_coe` lemmas tying the bundled data to the source notation.
-/

public section

namespace Ch7

/-- The representative lift of a unit of `ZMod n` to a unit of `ZMod (n ^ 2)`: the source's
`[a]ₙ ↦ [a]ₙ²`. Concretely `ZMod.unitOfCoprime ((a : ZMod n).val)`, whose class in `ZMod (n ^ 2)` is
the class of the representative `(a : ZMod n).val`; this is well defined because a unit of `ZMod n`
has a representative coprime to `n`, hence to `n ^ 2`. -/
noncomputable def unitLift (n : ℕ) (a : (ZMod n)ˣ) : (ZMod (n ^ 2))ˣ :=
  ZMod.unitOfCoprime ((a : ZMod n).val) ((ZMod.val_coe_unit_coprime a).pow_right 2)

/-- Companion of `unitLift`: the class in `ZMod (n ^ 2)` of the lift of `a` is the class of the
representative `(a : ZMod n).val`. -/
lemma unitLift_coe (n : ℕ) (a : (ZMod n)ˣ) :
    ((unitLift n a : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)) = ((a : ZMod n).val : ℕ) :=
  sorry

/-- The source's map `ℤₙ* → ℤₙ²*`, `[a]ₙ ↦ [a ^ n]ₙ²`, as a group homomorphism: lift the unit to
`ZMod (n ^ 2)` (`unitLift`) and raise to the `n`-th power. That this is multiplicative is precisely
the content of part (a) (the power of two lifts differs by an element congruent to `1` modulo `n`,
whose `n`-th power is `1` modulo `n ^ 2`). -/
noncomputable def powUnitHom (n : ℕ) : (ZMod n)ˣ →* (ZMod (n ^ 2))ˣ where
  toFun a := (unitLift n a) ^ n
  map_one' := sorry
  map_mul' := sorry

/-- Companion of `powUnitHom`: the underlying map sends `a` to `(unitLift n a) ^ n`, the source's
`[a ^ n]ₙ²`. -/
lemma powUnitHom_apply (n : ℕ) (a : (ZMod n)ˣ) :
    powUnitHom n a = (unitLift n a) ^ n :=
  sorry

/-- The source's element `α := [1 + n]ₙ² ∈ ℤₙ²*`, realized as the bundled unit of `ZMod (n ^ 2)`
with representative `1 + n` (`ZMod.unitOfCoprime (1 + n)`); it is a unit because `1 + n` is coprime
to `n`, hence to `n ^ 2`. -/
noncomputable def alpha (n : ℕ) : (ZMod (n ^ 2))ˣ :=
  ZMod.unitOfCoprime (1 + n)
    (((Nat.coprime_add_self_left).mpr (Nat.coprime_one_left n)).pow_right 2)

/-- Companion of `alpha`: the class in `ZMod (n ^ 2)` of `α` is `1 + n`, the source's
`[1 + n]ₙ²`. -/
lemma alpha_coe (n : ℕ) : ((alpha n : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)) = (1 + n : ℕ) :=
  sorry

/-- The source's map `ℤₙ × ℤₙ* → ℤₙ²*`, `([k]ₙ, [a]ₙ) ↦ [(1 + k n) a ^ n]ₙ²`, as a group
homomorphism: the first factor `ℤₙ` is the additive group written multiplicatively as
`Multiplicative (ZMod n)`, and the map is `k ↦ 1 + k n` (built from the representative
`(k : ZMod n).val`) on the first factor and `a ↦ (unitLift n a) ^ n` on the second. -/
noncomputable def decompHom (n : ℕ) : Multiplicative (ZMod n) × (ZMod n)ˣ →* (ZMod (n ^ 2))ˣ where
  toFun x :=
    ZMod.unitOfCoprime (1 + (x.1.toAdd : ZMod n).val * n)
        (((Nat.coprime_add_mul_right_left 1 n ((x.1.toAdd : ZMod n).val)).mpr
              (Nat.coprime_one_left n)).pow_right 2) *
      (unitLift n x.2) ^ n
  map_one' := sorry
  map_mul' := sorry

/-- Companion of `decompHom`: on a pair `(k, a)` the class in `ZMod (n ^ 2)` of the underlying map
is `(1 + k n) · a ^ n`, the source's `[(1 + k n) a ^ n]ₙ²`, where `k` is read through its canonical
representative `(k : ZMod n).val`. -/
lemma decompHom_apply (n : ℕ) (k : ZMod n) (a : (ZMod n)ˣ) :
    ((decompHom n (Multiplicative.ofAdd k, a) : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)) =
      (1 + k.val * n : ℕ) * (((unitLift n a : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2))) ^ n :=
  sorry

/-- The power map on the unit group modulo n². -/
def nthPowerUnitHom (n : ℕ) : (ZMod (n ^ 2))ˣ →* (ZMod (n ^ 2))ˣ where
  toFun u := u ^ n
  map_one' := one_pow n
  map_mul' u v := mul_pow u v n

/-- The subgroup (ℤₙ²*)ⁿ in part (a). -/
def nthPowerUnitSubgroup (n : ℕ) : Subgroup (ZMod (n ^ 2))ˣ :=
  (nthPowerUnitHom n).range

/-- The source map with its codomain restricted to the subgroup of n-th powers. -/
noncomputable def powUnitToPowerSubgroup (n : ℕ) :
    (ZMod n)ˣ →* nthPowerUnitSubgroup n where
  toFun u := ⟨powUnitHom n u, ⟨unitLift n u, rfl⟩⟩
  map_one' := Subtype.ext (powUnitHom n).map_one
  map_mul' u v := Subtype.ext ((powUnitHom n).map_mul u v)

/-- Exercise 7.7.3 (1). The map [a]ₙ ↦ [aⁿ]ₙ² is a group isomorphism onto the subgroup of
n-th powers when the distinct primes p and q satisfy the two non-divisibility conditions. -/
theorem exercise_7_7_3_powUnit_bijective (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpd : ¬ p ∣ (q - 1)) (hqd : ¬ q ∣ (p - 1)) :
    Function.Bijective (powUnitToPowerSubgroup (p * q)) :=
  sorry

/-- Exercise 7.7.3 (2). Shoup Exercise 7.71 (b), non-negative powers: with `α = [1 + n]ₙ²`
(`alpha n`), for every non-negative integer `k` one has `α ^ k = [1 + k n]ₙ²`, stated as the
equality of the classes of `α ^ k` and of `1 + k n` in `ZMod (n ^ 2)`. This holds for every `n`. -/
theorem exercise_7_7_3_alpha_pow_nat (n k : ℕ) :
    ((alpha n ^ k : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)) = (1 + k * n : ℕ) :=
  sorry

/-- Exercise 7.7.3 (3). Shoup Exercise 7.71 (b), order: for `n ≠ 0` the element `α = [1 + n]ₙ²`
(`alpha n`) has multiplicative order `n`. -/
theorem exercise_7_7_3_alpha_orderOf (n : ℕ) (hn : n ≠ 0) : orderOf (alpha n) = n :=
  sorry

/-- Exercise 7.7.3 (4). Shoup Exercise 7.71 (b), all integer powers: for every integer `k` one has
`α ^ k = [1 + k n]ₙ²`, stated as the equality of the classes of `α ^ k` and of the integer
`1 + k * n` in `ZMod (n ^ 2)`. -/
theorem exercise_7_7_3_alpha_zpow (n : ℕ) (k : ℤ) :
    ((alpha n ^ k : (ZMod (n ^ 2))ˣ) : ZMod (n ^ 2)) = (1 + k * n : ℤ) :=
  sorry

/-- Exercise 7.7.3 (5). Shoup Exercise 7.71 (c): under the same hypotheses as (1), the map
`ℤₙ × ℤₙ* → ℤₙ²*`, `([k]ₙ, [a]ₙ) ↦ [(1 + k n) a ^ n]ₙ²` (`decompHom (p * q)`, with the first factor
read as the multiplicative group `Multiplicative (ZMod n)`) is a group isomorphism, i.e. a bijective
group homomorphism. -/
theorem exercise_7_7_3_decomp_bijective (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpd : ¬ p ∣ (q - 1)) (hqd : ¬ q ∣ (p - 1)) :
    Function.Bijective (decompHom (p * q)) :=
  sorry

theorem exercise_7_7_3_powUnitHom_of_representative {n : ℕ} (hn : 0 < n)
    (a : (ZMod n)ˣ) (z : ℤ) (hz : (a : ZMod n) = (z : ZMod n)) :
    (powUnitHom n a : ZMod (n ^ 2)) = (z : ZMod (n ^ 2)) ^ n := by
  sorry

end Ch7

end

-- Canonical mathlib owners and source-facing bridges reused by Exercise 7.7.3.
#check @ZMod.unitOfCoprime
#check @ZMod.val_coe_unit_coprime
#check @MulEquiv.ofBijective
#check @orderOf
#check @Ch7.unitLift
#check @Ch7.unitLift_coe
#check @Ch7.powUnitHom
#check @Ch7.powUnitHom_apply
#check @Ch7.alpha
#check @Ch7.alpha_coe
#check @Ch7.decompHom
#check @Ch7.decompHom_apply
#check @Ch7.exercise_7_7_3_powUnit_bijective
#check @Ch7.exercise_7_7_3_alpha_pow_nat
#check @Ch7.exercise_7_7_3_alpha_orderOf
#check @Ch7.exercise_7_7_3_alpha_zpow
#check @Ch7.exercise_7_7_3_decomp_bijective
