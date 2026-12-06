/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_7_Fermat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Carmichael numbers (source §10.2, Definition 10.1.3)

Source (Shoup, §10.2, Definition 10.1.3): there are odd composite numbers `n` with
`Lₙ = Zₙ*`, where `Lₙ = Ch10.fermatSet n` is the Fermat set of §10.2 (the residues
`α ∈ Zₙ⁺` with `α^(n-1) = 1`). Such numbers are called *Carmichael numbers*; the smallest is
`561 = 3 · 11 · 17`.

This module owns the reusable primitive `Ch10.IsCarmichael n`: the source-faithful `Prop`-valued
predicate asserting that `n` is odd, composite (`1 < n` and not prime), and satisfies the
defining set equality `fermatSet n = Zₙ*`. The source's `Zₙ*` is the image of the unit-group
coercion `Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))` inside the fixed carrier `Set (ZMod n)`
shared by `fermatSet` and `millerRabinNonzero`, so the defining equality is a plain `Set`
equality requiring no coercions. Downstream items (Theorem 10.2, Exercise 10.2) consume the
predicate directly, so it is kept here rather than folded into the source-facing target.

The definitional normal form `isCarmichael_def`, the source's smallest-example datum
`isCarmichael_561`/`factor_561`, and the per-base "Fermat test passes for every base" bridge
`isCarmichael_iff_probablePrime` are owned here as well; the source-facing target
`Ch10/Definition_10_1_3.lean` re-exposes them under the verbatim `Definition 10.1.3` label.
-/

@[expose] public section

namespace Ch10

/-- A natural number `n` is a *Carmichael number* (Shoup, Definition 10.1.3): it is odd,
composite (`1 < n` and not prime), and the Fermat set `Lₙ = fermatSet n` coincides with the unit
group `Zₙ* = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))` of `ZMod n`. -/
def IsCarmichael (n : ℕ) : Prop :=
  Odd n ∧ ¬ n.Prime ∧ 1 < n ∧
    fermatSet n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))

/-- Normal form of the Carmichael-number predicate: `n` is Carmichael exactly when `n` is odd,
composite (`¬ n.Prime ∧ 1 < n`), and `fermatSet n = Zₙ*`. Downstream statements rewrite with this
rather than unfolding the definition body. -/
theorem isCarmichael_def (n : ℕ) :
    IsCarmichael n ↔
      Odd n ∧ ¬ n.Prime ∧ 1 < n ∧
        fermatSet n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) :=
  Iff.rfl

/-- The oddness condition of a Carmichael number: `IsCarmichael n` implies `n` is odd, the
source's "odd composite numbers". -/
theorem isCarmichael_odd (n : ℕ) (h : IsCarmichael n) : Odd n :=
  h.1

/-- The compositeness condition of a Carmichael number: `IsCarmichael n` implies `n` is composite,
i.e. `¬ n.Prime ∧ 1 < n` (`1 < n` is kept because the source's composites are `> 1`). -/
theorem isCarmichael_not_prime (n : ℕ) (h : IsCarmichael n) : ¬ n.Prime ∧ 1 < n :=
  ⟨h.2.1, h.2.2.1⟩

/-- The defining set condition of a Carmichael number: `IsCarmichael n` implies
`fermatSet n = Zₙ*`, the source's `Lₙ = Zₙ*` clause. -/
theorem isCarmichael_fermatSet_eq (n : ℕ) (h : IsCarmichael n) :
    fermatSet n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) :=
  h.2.2.2

/-- Constructor form of the Carmichael-number predicate from the source's three conditions: an odd
composite `n` with `fermatSet n = Zₙ*` is Carmichael. -/
theorem isCarmichael_of (n : ℕ) (hodd : Odd n) (hprime : ¬ n.Prime) (hgt : 1 < n)
    (heq : fermatSet n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))) :
    IsCarmichael n :=
  ⟨hodd, hprime, hgt, heq⟩

/-- Source-facing bridge: the Carmichael-number definition read as "the Fermat test passes for
every base". A nonzero residue `a` lies in `fermatSet n` exactly when `a ^ (n - 1) = 1`, so the
defining equality `fermatSet n = Zₙ*` says that every unit base `a : (ZMod n)ˣ` satisfies
`(a : ZMod n) ^ (n - 1) = 1`; the odd and composite conditions are kept as in the source. -/
theorem isCarmichael_iff_probablePrime (n : ℕ) :
    IsCarmichael n ↔
      Odd n ∧ ¬ n.Prime ∧ 1 < n ∧
        ∀ u : (ZMod n)ˣ, (u : ZMod n) ^ (n - 1) = 1 :=
  sorry

/-- The smallest Carmichael number: `561` is Carmichael, matching the source's
`561 = 3 · 11 · 17`. This is the reusable foundation version of the source's explicit smallest
example, re-exposed under the `Definition 10.1.3` label in `Ch10/Definition_10_1_3.lean`. -/
theorem isCarmichael_561 : IsCarmichael 561 :=
  sorry

/-- The factorization of the smallest Carmichael number: `561 = 3 · 11 · 17`, the source's
explicit value, re-exposed under the `Definition 10.1.3` label in `Ch10/Definition_10_1_3.lean`. -/
theorem factor_561 : 561 = 3 * 11 * 17 := by decide

end Ch10
