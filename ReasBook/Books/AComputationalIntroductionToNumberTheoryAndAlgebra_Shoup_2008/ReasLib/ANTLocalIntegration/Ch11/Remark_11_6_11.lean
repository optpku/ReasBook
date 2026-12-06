/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_6_1_DiffieHellmanProblem

/-!
# Remark 11.6.11: the decisional Diffie–Hellman problem

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 356.




The remark names a decision problem rather than asserting a theorem: given public data
`(γ, α, β)` of a Diffie–Hellman instance and a candidate value `Γ`, decide whether the triple
`Γ` is of the form `(γ ^ x, γ ^ y, γ ^ (x * y))`. The predicate
`isDecisionalDiffieHellmanAnswer` records this recognition problem on public data, and the bridge
`isDecisionalDiffieHellmanAnswer_ofPresentation` relates it to the computational answer relation
`IsDiffieHellmanAnswer` of Definition 11.6.1 on presentations with stored
secrets `x`, `y`. The absence of a known efficient algorithm and the
reliance of protocols on the problem's difficulty are computational hardness statements that are
not formalised as Lean claims here.

Statements only; every `Prop`-valued proof body is exactly `:= sorry`.
-/

@[expose] public section

namespace DiscreteLog

universe u

variable {G : Type u} [CommGroup G]

/-- Remark 11.6.11: the decisional Diffie–Hellman problem. Given public group elements `γ`, `A`,
`B` and a candidate `C`, the triple `(γ, A, B, C)` is accepted when `A = γ ^ x`, `B = γ ^ y` and
`C = γ ^ (x * y)` for some exponents `x`, `y`, i.e. when a solution of the Diffie–Hellman problem
built from the public keys `A`, `B` is recognised. This is the source's decision problem of
recognising a solution of the Diffie–Hellman problem; it mentions no efficiency or hardness
requirement. -/
def isDecisionalDiffieHellmanAnswer (γ A B C : G) : Prop :=
  ∃ x y : ℕ, A = γ ^ x ∧ B = γ ^ y ∧ C = γ ^ (x * y)

/-- Characterisation of the decisional problem on public data: this is the acceptance condition
of `isDecisionalDiffieHellmanAnswer` unfolded, expressed as the existence of exponents `x`, `y`
with `A = γ ^ x`, `B = γ ^ y` and `C = γ ^ (x * y)`. -/
theorem isDecisionalDiffieHellmanAnswer_iff (γ A B C : G) :
    isDecisionalDiffieHellmanAnswer γ A B C ↔
      ∃ x y : ℕ, A = γ ^ x ∧ B = γ ^ y ∧ C = γ ^ (x * y) :=
  sorry

/-- On a presentation of the Diffie–Hellman problem built from the secret exponents `x`, `y`, the
public tuple `(γ, γ ^ x, γ ^ y)` with candidate `C` is accepted iff `C = γ ^ (x * y)`. This is the
bridge from the decisional problem on public data to the computational answer relation
`IsDiffieHellmanAnswer`; it is stated only for presentations whose stored secrets are `x`, `y`,
since the public keys alone determine the answer exponent only modulo `orderOf γ`. The answer
relation `IsDiffieHellmanAnswer` of Definition 11.6.1 is rechecked below. -/
theorem isDecisionalDiffieHellmanAnswer_ofPresentation (params : DiffieHellmanParameters G)
    (x y : ℕ) (C : G) :
    isDecisionalDiffieHellmanAnswer params.generator
        (DiffieHellmanProblem.ofPresentation params x y).alphaKey
        (DiffieHellmanProblem.ofPresentation params x y).betaKey C ↔
      C = DiffieHellmanProblem.present (DiffieHellmanPresentation.ofSecrets params x y) :=
  sorry

/-- Membership bridge: for a presentation built from the secret exponents `x`, `y`, the answer
`γ ^ (x * y)` is exactly the computational Diffie–Hellman answer `DiffieHellmanProblem.present P` of the presentation,
so the decisional acceptance relation contains the source's answer data. -/
theorem isDecisionalDiffieHellmanAnswer_present (params : DiffieHellmanParameters G)
    (x y : ℕ) :
    isDecisionalDiffieHellmanAnswer params.generator
        (DiffieHellmanProblem.ofPresentation params x y).alphaKey
        (DiffieHellmanProblem.ofPresentation params x y).betaKey
        (DiffieHellmanProblem.present (DiffieHellmanPresentation.ofSecrets params x y)) :=
  sorry

-- Canonical reuse of the computational Diffie–Hellman answer owner of Definition 11.6.1.
#check @IsDiffieHellmanAnswer
#check @IsDiffieHellmanAnswer_iff
#check @DiffieHellmanProblem.present

end DiscreteLog

end
