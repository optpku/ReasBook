/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_1_Parameters
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_3_KEYGEN
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Definition_11_6_1_DiffieHellmanProblem
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Proposition_11_6_1_SharedKey

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Remark_11_6_1

/-! If x is any discrete logarithm of α to the public generator, β^x equals the shared value.
The algebraic statement applies to each counterpart in the same subgroup. -/

@[expose] public section

namespace DiscreteLog

theorem exercise_11_6_2 {G : Type u} [CommGroup G] (P : DiffieHellmanPresentation G) (x : ℕ)
    (hlog : P.toProblem.alphaKey = P.toProblem.gamma ^ x) :
    DiffieHellmanProblem.present P = P.toProblem.betaKey ^ x :=
  (remark_11_6_1_solver_bridge P x hlog).symm

/-- Exercise 11.6.2 (2): given `x = log_γ α`, an attacker can compute the key that Alice shares
with any other user whose public key is `β = γ ^ y`. Raising the counterpart's public key to the
known exponent `x` yields the attacker's value `β ^ x = (γ ^ y) ^ x = γ ^ (x * y)`, which is the
shared key `κ` rendered by the bundle (`S.sharedValue`); the counterpart's secret `y` is never
needed. Stated on the bundled `DiffieHellmanSharedKey`, so it covers any other user, not merely a
bundled Bob. -/
theorem exercise_11_6_2_anyCounterpart {G : Type u} [CommGroup G] (S : DiffieHellmanSharedKey G) :
    S.bobPublicKey ^ S.aliceSecret = S.sharedValue :=
  sorry

theorem exercise_11_6_2_present_eq_sharedValue {G : Type u} [CommGroup G]
    (P : DiffieHellmanPresentation G) (x : ℕ)
    (hlog : P.toProblem.alphaKey = P.toProblem.gamma ^ x) :
    P.toProblem.betaKey ^ x =
      (DiffieHellmanSharedKey.ofSecrets P.params.generator P.leftSecret P.rightSecret).sharedValue :=
  (exercise_11_6_2 P x hlog).symm.trans (DiffieHellmanProblem.present_eq_sharedValue P)

/-- Exercise 11.6.2 (2), spread out over the counterpart's secret `y`: for any user sharing a key
with Alice, the attacker's value `β ^ x` (with `β = γ ^ y`) equals the shared key
`κ = S.sharedValue`, so only the counterpart's public key `β = γ ^ y` is needed. -/
theorem exercise_11_6_2_anyCounterpart_sharedValue {G : Type u} [CommGroup G]
    (S : DiffieHellmanSharedKey G) (y : ℕ)
    (hcounter : S.bobPublicKey = S.generatedBy ^ y) :
    S.bobPublicKey ^ S.aliceSecret = S.sharedValue :=
  sorry

/-- Bridge to the bundled shared-key owner: for the bundled key of secrets `x`, `y`, the attacker
who knows `x` recomputes Alice's side `β ^ x` as `γ ^ (x * y)`, which is the bundled
`sharedValue`. -/
theorem exercise_11_6_2_ofSecrets_sharedValue {G : Type u} [CommGroup G] (gamma : G) (x y : ℕ) :
    (DiffieHellmanSharedKey.ofSecrets gamma x y).bobPublicKey ^ x =
      (DiffieHellmanSharedKey.ofSecrets gamma x y).sharedValue :=
  sorry

end DiscreteLog
