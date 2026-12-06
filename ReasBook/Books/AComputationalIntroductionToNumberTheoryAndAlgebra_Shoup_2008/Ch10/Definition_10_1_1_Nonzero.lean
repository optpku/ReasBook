/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The non-zero residues `Zₙ⁺` of Shoup §10.2 (source Definition 10.1.1)

Definition 10.1.1 fixes `Zₙ⁺`, the set of non-zero elements of `Zₙ` (Shoup §10.1), and records two
basic facts used throughout §10.2:

* `|Zₙ⁺| = n - 1`;
* if `n` is prime then `Zₙ⁺ = Zₙ*`, the group of units of `Zₙ`.

The carrier `Zₙ⁺` is the existing project owner `Ch10.millerRabinNonzero n` (the set
`{a : ZMod n | a ≠ 0}`), and `Zₙ*` is the unit set `{a : ZMod n | IsUnit a}`; the range spelling
`Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))` used elsewhere in the chapter is bridged by
`millerRabinNonzero_eq_units_of_prime_range`. These two facts are stated as reusable `Prop`-valued
lemmas so that later §10.2 items (e.g. Theorem 10.1) can cite the source clauses directly without
unfolding the set-builder. Only the proof bodies are deferred.
-/

public section

namespace Ch10

/-- Definition 10.1.1 (Shoup §10.2): the non-zero residues `Zₙ⁺` have cardinality `n - 1`, i.e.
`|Zₙ⁺| = n - 1`. Stated with `Nat.card` on the fixed carrier `Set (ZMod n)`, so no finiteness
hypothesis is needed; for `n = 0` both sides reduce to `0`. -/
theorem card_millerRabinNonzero (n : ℕ) : Nat.card (millerRabinNonzero n) = n - 1 :=
  sorry

/-- Definition 10.1.1 (Shoup §10.2): if `n` is prime then `Zₙ⁺ = Zₙ*`, i.e. every non-zero
residue modulo a prime is a unit. `Zₙ*` is written as the unit set `{a : ZMod n | IsUnit a}`,
matching the spelling used by `OneSidedPrimalityTest.prime_L`. -/
theorem millerRabinNonzero_eq_units_of_prime {n : ℕ} (hn : n.Prime) :
    millerRabinNonzero n = {a : ZMod n | IsUnit a} :=
  sorry

/-- Definition 10.1.1 (Shoup §10.2), range spelling of `Zₙ⁺ = Zₙ*` for prime `n`: the non-zero
residues are exactly the residue classes of the units `(ZMod n)ˣ`, matching the
`Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))` spelling used by `fermatSet` and `IsCarmichael`. -/
theorem millerRabinNonzero_eq_units_of_prime_range {n : ℕ} (hn : n.Prime) :
    millerRabinNonzero n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) :=
  sorry

end Ch10
