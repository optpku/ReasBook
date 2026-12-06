/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_6_1_DiffieHellmanProblem

/-!
# Definition 11.6.1: the Diffie–Hellman problem

Source (Shoup, §11.3 *The Diffie–Hellman key establishment protocol*): given the public generator
`γ` together with the two public keys `α = γ ^ x` and `β = γ ^ y`, the problem of computing
`κ = γ ^ (x * y)` from `α` and `β` is called the Diffie–Hellman problem.

The problem is a computation on the public inputs `(γ, α, β)` in the subgroup `⟨γ⟩` of prime order
`q`; the exponents `x`, `y` are not available to the solver. The labeled entry
`diffieHellmanProblem` is therefore the set of correct answers computed from the public input alone:
`κ` is a correct answer exactly when `κ = β ^ e` for an exponent `e` of `α`. The secret-bearing
presentation `DiffieHellmanPresentation.ofSecrets params x y` and its answer
`DiffieHellmanProblem.present` are the correctness witnesses, not the solver's input. The companion
`diffieHellmanProblem_spec` records the source side conditions together with the presentation
bridge, `diffieHellmanProblem_ofPresentation` evaluates the answer set on the canonical
construction, and `diffieHellmanProblem_solver` records that the correct answers are exactly the
candidate values a solver has to produce. Sharing with the key of Proposition 11.6.1 and the
discrete-log bridge live in the foundation module.

The source's remark that hardness of the discrete logarithm problem does not by itself establish
hardness of this problem is commentary; no algorithm, cost model, success probability or hardness
assumption is introduced. Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

universe u

namespace DiscreteLog

/-- Definition 11.6.1 (Diffie–Hellman problem). Given the public generator `γ` of the §11.3
telephone book and the two public keys `α = γ ^ x`, `β = γ ^ y` in the subgroup `⟨γ⟩` of prime
order `q`, the Diffie–Hellman problem is to compute the value `κ = γ ^ (x * y)` from `α` and `β`.
The problem's answer set is stated on the public data only: `κ` is correct when `κ = β ^ e` for an
exponent `e` of `α`; the exponents `x`, `y` are not part of the input. -/
def diffieHellmanProblem {G : Type u} [CommGroup G] (P : DiffieHellmanProblem G) : Set G :=
  P.correctAnswers

/-- Definition 11.6.1 (1). The answer set is the set of public-input correct answers `β ^ e` for
exponents `e` of `α`; the problem instance carries the source's side conditions: `γ` is the
telephone-book generator of order `q`, and both public keys lie in the subgroup `⟨γ⟩`. On the honest
secret-bearing presentation, the concrete value `γ ^ (x * y)` is a member of this set. -/
theorem diffieHellmanProblem_spec {G : Type u} [CommGroup G] (P : DiffieHellmanProblem G) :
    diffieHellmanProblem P = {κ : G | ∃ e : ℕ, P.alphaKey = P.gamma ^ e ∧ κ = P.betaKey ^ e} ∧
      P.gamma = P.params.generator ∧ orderOf P.gamma = P.params.q ∧
        P.alphaKey ∈ Subgroup.zpowers P.gamma ∧ P.betaKey ∈ Subgroup.zpowers P.gamma :=
  sorry

/-- Definition 11.6.1 (2). On the problem built from the telephone-book parameters and the secret
exponents `x`, `y`, the correctness value `γ ^ (x * y)` is a correct answer for the public input
`(γ, α, β)`. -/
theorem diffieHellmanProblem_ofPresentation {G : Type u} [CommGroup G]
    (params : DiffieHellmanParameters G) (x y : ℕ) :
    DiffieHellmanProblem.present (DiffieHellmanPresentation.ofSecrets params x y) ∈
      diffieHellmanProblem (DiffieHellmanProblem.ofPresentation params x y) :=
  sorry

/-- Definition 11.6.1 (3). A solver's candidate answer is correct exactly when it belongs to the
Diffie–Hellman answer set of the public problem instance. -/
theorem diffieHellmanProblem_solver {G : Type u} [CommGroup G] (P : DiffieHellmanProblem G)
    (κ : G) : κ ∈ diffieHellmanProblem P ↔ IsDiffieHellmanAnswer P κ :=
  sorry

end DiscreteLog
