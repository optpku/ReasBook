/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.PowerLaws

public section

/- Proposition 2.5.1: for all `α β : ZMod n` (the residue classes modulo `n`) and all natural
numbers `k`, `ℓ`, the identities (2.7) hold: `(α ^ ℓ) ^ k = α ^ (k * ℓ) = (α ^ k) ^ ℓ`,
`α ^ (k + ℓ) = α ^ k * α ^ ℓ`, and `(α * β) ^ k = α ^ k * β ^ k`. -/
#check (ZMod.pow_laws_nat :
  ∀ {n : ℕ} (α β : ZMod n) (k ℓ : ℕ),
    (α ^ ℓ) ^ k = α ^ (k * ℓ) ∧ (α ^ ℓ) ^ k = (α ^ k) ^ ℓ ∧
      α ^ (k + ℓ) = α ^ k * α ^ ℓ ∧ (α * β) ^ k = α ^ k * β ^ k)

/- Proposition 2.5.1: if `α β : (ZMod n)ˣ` lie in the unit group `Z_n^*`, the same identities
(2.7) hold for all integers `k`, `ℓ`. -/
#check (ZMod.pow_laws_int :
  ∀ {n : ℕ} (α β : (ZMod n)ˣ) (k ℓ : ℤ),
    (α ^ ℓ) ^ k = α ^ (k * ℓ) ∧ (α ^ ℓ) ^ k = (α ^ k) ^ ℓ ∧
      α ^ (k + ℓ) = α ^ k * α ^ ℓ ∧ (α * β) ^ k = α ^ k * β ^ k)

end
