/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_5_4
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Definition 11.2.1: the discrete-logarithm problem in `Z_p^*`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 347.




This item identifies an existing notion rather than introducing new data: the discrete logarithm
`log_γ α` of `α` to base `γ`. Its canonical Lean owners already live in the Chapter 10 foundation
and are reused verbatim here:

* `Ch10.logNat γ q h α hα : ℕ` — the integer view "used throughout the chapter", the unique
  `x` with `0 ≤ x < q` and `α = γ ^ x` (`Ch10.logNat_spec`, `Ch10.logNat_lt`).
* `Ch10.logZMod γ q h α hα : ZMod q` — the class view in `ℤ_q`, with defining property
  `Ch10.logZMod_spec` and the exponentiation link `Ch10.logZMod_powZMod`.
* `Ch10.powZMod γ q h : ZMod q →* G` — the exponentiation `x ↦ γ ^ x` for `x ∈ ℤ_q`.

The precise source setup — `p` prime, `γ` generating a subgroup of `Z_p^*` of order `q`, and a given
`α` in that subgroup — is recorded once as hypothesis data of the labeled bridge
`DiscreteLog.definition_11_2_1_discreteLogProblem`: the discrete logarithm exists and is pinned down
to the source range `0 ≤ x < q`. The source's informal cost commentary (worst-case exponential time,
"by no means the best possible", "in some special cases not so bad") is contextual prose, not a
precise statement; it is deliberately *not* formalized as a theorem, axiom, or running-time bound.

Statements only; the deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

/-- Definition 11.2.1: the discrete-logarithm problem in `Z_p^*`. Let `p` be a prime, `q` a divisor
of `p - 1`, and let `γ : (ZMod p)ˣ` be a base generating a subgroup of `Z_p^*` of order `q`
(`hγ : orderOf γ = q`), with a given `α` in that subgroup (`hα : α ∈ Subgroup.zpowers γ`). Then
`log_γ α` is well defined in the source's range: there is an integer exponent `x` with
`γ ^ x = α` and `0 ≤ x < q`. This exponent is exactly the canonical value `Ch10.logNat γ q h α hα`
(equivalently its class view `Ch10.logZMod` and the exponentiation `Ch10.powZMod`); the statement
records the existence and range pinning of `log_γ α`, the content of the §11.2 setup, without
recreating a new owner for the logarithm. -/
theorem definition_11_2_1_discreteLogProblem (p q : ℕ) (hp : p.Prime) (hqdiv : q ∣ p - 1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ) :
    ∃ x : ℕ, γ ^ x = α ∧ x < q :=
  sorry

end DiscreteLog

-- Canonical anchors for Definition 11.2.1: the reused discrete-logarithm owners `logNat`
-- (integer view) and `logZMod` (`ℤ_q` view), their defining specifications, the exponentiation
-- hom `powZMod`, and the generated-subgroup / order primitives behind the §11.2 setup.
#check @Ch10.logNat
#check @Ch10.logZMod
#check @Ch10.logNat_spec
#check @Ch10.logZMod_spec
#check @Ch10.logNat_cast_zmod
#check @Ch10.logZMod_powZMod
#check @Ch10.powZMod
#check @Subgroup.zpowers
#check @Subgroup.mem_zpowers_iff
#check @orderOf

end
