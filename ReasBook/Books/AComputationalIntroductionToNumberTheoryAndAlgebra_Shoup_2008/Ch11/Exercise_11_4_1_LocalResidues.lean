/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_7_3_CyclicAmbient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_5_1_DiscreteLog
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# The local residues `xᵢ` of the §11.2.4 discrete-log reduction (foundation for Exercise 11.4.1)

Source (Shoup, §11.2.4): given a prime `p` with prime factorization `p - 1 = ∏ᵢ qᵢ^{eᵢ}`, a
generator `γ` of `Z_p^*`, and `α ∈ Z_p^*` with `α = γ ^ x`, the global exponent `x = log_γ α` is
reduced to *local* exponents `xᵢ`: for each prime power `qᵢ^{eᵢ}`, `xᵢ` is the discrete logarithm of
`α ^ ((p - 1) / qᵢ^{eᵢ})` to the base `γ ^ ((p - 1) / qᵢ^{eᵢ})`, and it satisfies
`0 ≤ xᵢ < qᵢ^{eᵢ}` together with `x ≡ xᵢ (mod qᵢ^{eᵢ})`.

This module owns the reusable primitive behind that reduction, stated in the generic finite cyclic
ambient form of Remark 11.7.3 (`[IsCyclicAmbient G]`, base `γ` with `⟨γ⟩ = ⊤`, order parameter `n`
dividing `Nat.card G`):

* `DiscreteLog.localLogFamily` — the concrete `ℕ`-valued local-exponent family `xᵢ`, built from the
  canonical integer discrete-log owner `Ch10.discreteLog`, so the data is explicit;
* `DiscreteLog.isCRTReduction` — the `Prop`-valued reduction predicate gathering the source's
  local relation, range, and congruence clauses for an arbitrary candidate residue family.

Each index runs over the support of `Nat.factorization n` and the source's prime power `qᵢ^{eᵢ}` is
the concrete `q ^ n.factorization q`.

Statements only; every deferred proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

variable {G : Type u} [Group G] [IsCyclicAmbient G]

/-- The cofactor power of the source's §11.2.4 local residue: `γ ^ (n / d)` for the cofactor
`d = q ^ n.factorization q` of the prime power `qᵢ^{eᵢ}`. -/
abbrev cofactorPow (γ : G) (n q : ℕ) : G :=
  γ ^ (n / q ^ n.factorization q)

/-- Power-membership bridge behind the source's local residue: if `α = γ ^ x`, then
`α ^ (n / d) = (γ ^ (n / d)) ^ x` lies in `⟨γ ^ (n / d)⟩`, so the local logarithm is defined. -/
theorem cofactorPow_pow_mem (γ α : G) (x n q : ℕ) (hx : γ ^ x = α) :
    α ^ (n / q ^ n.factorization q) ∈ Subgroup.zpowers (cofactorPow γ n q) := sorry

/-- Order certificate behind the source's local residue: when `γ` generates `G` and the prime
power `q ^ n.factorization q` divides the order parameter `n`, the base `cofactorPow γ n q` has
order dividing `q ^ n.factorization q`, so the local logarithm over that modulus is defined. -/
theorem cofactorPow_orderOf_dvd (γ : G) (n q : ℕ) (hgen : Subgroup.zpowers γ = ⊤)
    (hn : n ∣ Nat.card G) (hq : q ∈ n.factorization.support) :
    orderOf (cofactorPow γ n q) ∣ q ^ n.factorization q := sorry

/-- The source's local exponents `xᵢ` of §11.2.4. For a generating base `γ`, an exponent
parameter `n` with `n ∣ Nat.card G`, a target `α ∈ ⟨γ⟩`, and a prime `q` in the support of the
factorization of `n` (so `n.factorization q` is the source's exponent `eᵢ`), the local exponent is
the discrete logarithm of `α ^ (n / q ^ n.factorization q)` to the base `cofactorPow γ n q`, taken
over the prime power `q ^ n.factorization q`. It is built from `Ch10.discreteLog`, so it is
concrete data in `Type`. -/
noncomputable def localLogFamily (γ : G) (hn : n ∣ Nat.card G) (hgen : Subgroup.zpowers γ = ⊤)
    (α : G)
    (hα : ∀ q ∈ n.factorization.support,
      α ^ (n / q ^ n.factorization q) ∈ Subgroup.zpowers (cofactorPow γ n q))
    (q : ℕ) (hq : q ∈ n.factorization.support) : ℕ :=
  Ch10.discreteLog (cofactorPow γ n q) (q ^ n.factorization q)
    (cofactorPow_orderOf_dvd γ n q hgen hn hq)
    (α ^ (n / q ^ n.factorization q)) (hα q hq)

/-- Specification of the source's local exponents `xᵢ`: the local exponent satisfies the defining
relation `(γ ^ (n / qᵢ^{eᵢ})) ^ xᵢ = α ^ (n / qᵢ^{eᵢ})`. -/
theorem localLogFamily_spec_pow (γ : G) (hn : n ∣ Nat.card G) (hgen : Subgroup.zpowers γ = ⊤)
    (α : G)
    (hα : ∀ q ∈ n.factorization.support,
      α ^ (n / q ^ n.factorization q) ∈ Subgroup.zpowers (cofactorPow γ n q))
    (q : ℕ) (hq : q ∈ n.factorization.support) :
    (cofactorPow γ n q) ^ localLogFamily γ hn hgen α hα q hq
        = α ^ (n / q ^ n.factorization q) := sorry

/-- Specification of the source's local exponents `xᵢ`: the source range
`xᵢ < qᵢ^{eᵢ}`, i.e. `xᵢ < q ^ n.factorization q`. -/
theorem localLogFamily_spec_lt (γ : G) (hn : n ∣ Nat.card G) (hgen : Subgroup.zpowers γ = ⊤)
    (α : G)
    (hα : ∀ q ∈ n.factorization.support,
      α ^ (n / q ^ n.factorization q) ∈ Subgroup.zpowers (cofactorPow γ n q))
    (q : ℕ) (hq : q ∈ n.factorization.support) :
    localLogFamily γ hn hgen α hα q hq < q ^ n.factorization q := sorry

/-- The source's CRT reduction predicate of §11.2.4: for a base `γ` of exponent-parameter `n` and
an element `α = γ ^ x`, a candidate local-residue family `xi` satisfies the source's
per-prime-power conclusions — each `xi q hq` is the local log of
`α ^ (n / q ^ n.factorization q)` to the base `cofactorPow γ n q`, lies in the source range
`xi q hq < q ^ n.factorization q`, and is congruent to the global exponent,
`x ≡ xi q hq [MOD q ^ n.factorization q]`. -/
def isCRTReduction (γ α : G) (x n : ℕ)
    (xi : (q : ℕ) → q ∈ n.factorization.support → ℕ) : Prop :=
  ∀ (q : ℕ) (hq : q ∈ n.factorization.support),
    (cofactorPow γ n q) ^ xi q hq = α ^ (n / q ^ n.factorization q)
      ∧ xi q hq < q ^ n.factorization q
      ∧ x ≡ xi q hq [MOD q ^ n.factorization q]

/-- The concrete local-residue family of §11.2.4 satisfies the source's reduction predicate: it
obeys the local defining relation and range, and is congruent to the global exponent modulo each
prime power `qᵢ^{eᵢ}`. -/
theorem isCRTReduction_localLogFamily (γ α : G) (x n : ℕ) (hgen : Subgroup.zpowers γ = ⊤)
    (hn : n ∣ Nat.card G) (hx : γ ^ x = α)
    (hα : ∀ q ∈ n.factorization.support,
      α ^ (n / q ^ n.factorization q) ∈ Subgroup.zpowers (cofactorPow γ n q)) :
    isCRTReduction γ α x n (fun q hq ↦ localLogFamily γ hn hgen α hα q hq) := sorry

end DiscreteLog
