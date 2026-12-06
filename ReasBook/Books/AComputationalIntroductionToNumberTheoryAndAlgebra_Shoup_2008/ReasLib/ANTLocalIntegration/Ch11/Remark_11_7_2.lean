/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_7_1
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Remark 11.7.2: the least primitive root modulo `p`

Source (Shoup, §11.4 Notes, Remark 11.7.2): related to constructing a generator of
`Z_p^* = (ZMod p)ˣ` is the question of how big the smallest positive integer `g` is such that
`[g]_p` generates `Z_p^*`, i.e. the smallest positive primitive root modulo `p`.

Formalization map. The residue class `[g]_p` is `(g : ZMod p)` and "generates `Z_p^*`" is
`IsPrimitiveRoot (g : ZMod p) (p - 1)` (a generator of the cyclic group of order `p - 1`, e.g. via
`IsPrimitiveRoot.iff_orderOf`). The least positive primitive root is the concrete natural number
`DiscreteLog.leastPrimitiveRoot p`, the minimum of the explicit finite set
`DiscreteLog.primitiveRootResidueSet p ⊆ {1, …, p - 1}` of positive representatives.

The literature bounds recorded in the source — under the generalized Riemann hypothesis
`g(p) = O(r^6 len(p)^2)` (Wang [104]) and `O(r^4 len(r)^4 len(p)^2)` (Shoup [95]) with `r` the
number of distinct prime divisors of `p - 1`, the unconditional bound
`g(p) = p^{1/4 + o(1)}`, and the observation that recognizing a primitive root efficiently is not
known without factoring `p - 1` — involve an unmodelled asymptotic/cost calculus and are recorded
here only in this docstring, not asserted as declarations.

Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

open Classical in
/-- The concrete finite set of positive representatives `g ∈ {1, …, p - 1}` whose residue class
`[g]_p = (g : ZMod p)` is a primitive root modulo the prime `p`, i.e. a generator of
`Z_p^* = (ZMod p)ˣ`. Classical decidability of the primitive-root predicate is opened only around
this definition, so the carrier carries no extra typeclass arguments. -/
noncomputable def primitiveRootResidueSet (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter (fun g ↦ IsPrimitiveRoot (g : ZMod p) (p - 1))

/-- Membership in the set of positive representatives of primitive roots modulo `p`: `g` lies in
`primitiveRootResidueSet p` exactly when `1 ≤ g ≤ p - 1` and `[g]_p` is a primitive root. -/
theorem primitiveRootResidueSet_mem (p : ℕ) [Fact p.Prime] (g : ℕ) :
    g ∈ primitiveRootResidueSet p ↔ 1 ≤ g ∧ g ≤ p - 1 ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) :=
  sorry

/-- There is a positive representative of a primitive root modulo every prime `p`, since
`Z_p^* = (ZMod p)ˣ` is cyclic (`ZMod.isCyclic_units_prime`). -/
theorem primitiveRootResidueSet_nonempty (p : ℕ) [Fact p.Prime] :
    ∃ g : ℕ, g ∈ primitiveRootResidueSet p :=
  sorry

/-- The source's least positive primitive root modulo `p`: the smallest `g ≥ 1` such that
`[g]_p` generates `Z_p^*`, realized as the minimum of the concrete finite set
`primitiveRootResidueSet p`. -/
noncomputable def leastPrimitiveRoot (p : ℕ) [Fact p.Prime] : ℕ :=
  (primitiveRootResidueSet p).min' (by
    obtain ⟨g, hg⟩ := primitiveRootResidueSet_nonempty p
    exact ⟨g, hg⟩)

/-- The least primitive root modulo `p` is a member of `primitiveRootResidueSet p`. -/
theorem leastPrimitiveRoot_mem (p : ℕ) [Fact p.Prime] :
    leastPrimitiveRoot p ∈ primitiveRootResidueSet p :=
  sorry

/-- Complete source-level spec of the least positive primitive root modulo `p`: it is positive
(`1 ≤ leastPrimitiveRoot p`), `[leastPrimitiveRoot p]_p` is a primitive root modulo `p` (a
generator of `Z_p^*`), and it is minimal among all positive primitive roots. -/
theorem leastPrimitiveRoot_spec (p : ℕ) [Fact p.Prime] :
    1 ≤ leastPrimitiveRoot p ∧
      IsPrimitiveRoot ((leastPrimitiveRoot p : ZMod p)) (p - 1) ∧
      ∀ g : ℕ, 1 ≤ g → IsPrimitiveRoot (g : ZMod p) (p - 1) →
        leastPrimitiveRoot p ≤ g :=
  sorry

/-- The least primitive root is bounded by any positive primitive root modulo `p`. -/
theorem leastPrimitiveRoot_le (p : ℕ) [Fact p.Prime] {g : ℕ} (hg : 1 ≤ g)
    (hprim : IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    leastPrimitiveRoot p ≤ g :=
  sorry

/-- Bridge to the canonical order API: for a unit `u ∈ Z_p^* = (ZMod p)ˣ` whose residue is
`[g]_p`, the class `[g]_p` is a primitive root modulo `p` exactly when `u` has multiplicative order
`p - 1`, via `IsPrimitiveRoot.iff_orderOf`. -/
theorem isPrimitiveRoot_iff_orderOf_unit (p : ℕ) [Fact p.Prime] {g : ℕ} {u : (ZMod p)ˣ}
    (hu : (u : ZMod p) = (g : ZMod p)) :
    IsPrimitiveRoot (g : ZMod p) (p - 1) ↔ orderOf u = p - 1 :=
  sorry

/-- Remark 11.7.2: the smallest positive integer `g` such that `[g]_p` generates
`Z_p^* = (ZMod p)ˣ` is the least positive primitive root modulo `p`, characterized as
`leastPrimitiveRoot p`: it is the positive primitive root that is minimal among all of them, so for
every positive primitive root `g` we have `leastPrimitiveRoot p ≤ g`. (The Wang/Shoup GRH bounds and
the unconditional `p^{1/4 + o(1)}` bound from the source are literature results under an unmodelled
asymptotic calculus and are not asserted here.) -/
theorem remark_11_7_2_leastPrimitiveRoot (p : ℕ) [Fact p.Prime] :
    (∃! g : ℕ, g ∈ primitiveRootResidueSet p ∧
        ∀ h : ℕ, h ∈ primitiveRootResidueSet p → g ≤ h) ∧
      ∀ g : ℕ, 1 ≤ g → IsPrimitiveRoot (g : ZMod p) (p - 1) →
        leastPrimitiveRoot p ≤ g :=
  sorry

theorem leastPrimitiveRoot_wang_bound (hGRH : ANTLocal.Ch12.DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      let r := (p - 1).primeFactors.card
      (leastPrimitiveRoot p : ℝ) ≤ C * (r : ℝ)^6 * (p.size : ℝ)^2 :=
  sorry

theorem leastPrimitiveRoot_shoup_bound (hGRH : ANTLocal.Ch12.DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      let r := (p - 1).primeFactors.card
      (leastPrimitiveRoot p : ℝ) ≤ C * (r : ℝ)^4 * (r.size : ℝ)^4 * (p.size : ℝ)^2 :=
  sorry

theorem leastPrimitiveRoot_unconditional_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      (leastPrimitiveRoot p : ℝ) ≤ (p : ℝ) ^ (1/4 + ε) :=
  sorry

end DiscreteLog

/-! Canonical anchors for Remark 11.7.2: the primitive-root predicate, its order-theoretic
characterization, and the cyclicity of `Z_p^*`. -/
#check @IsPrimitiveRoot
#check @IsPrimitiveRoot.iff_orderOf
#check @ZMod.isCyclic_units_prime
#check @IsCyclic.card_orderOf_eq_totient
