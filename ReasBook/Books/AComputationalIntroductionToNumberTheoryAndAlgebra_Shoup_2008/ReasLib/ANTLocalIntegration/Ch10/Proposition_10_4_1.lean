/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
/-! The standing special case is a Blum integer: p,q distinct primes and
both3 mod4. Omitting those congruences makes the one-power test's claimed
1/2 probability false. G is the full preimage of {±1}, not an arbitrary set. -/
@[expose] public section
namespace ANTLocal.Ch10.BlumPower
open ANTLocal.ExponentFactoring
theorem proper_preimage (p q f : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hp3 : p%4=3) (hq3 : q%4=3) (hf : 0<f) (hlambda : reducedTotient (p*q)∣f) :
    signedPowerPreimage (p*q) (oddPart f) ≠ ⊤ ∧
      2*Nat.card (signedPowerPreimage (p*q) (oddPart f)) ≤ Nat.card (ZMod (p*q))ˣ ∧
      ∀ a : (ZMod (p*q))ˣ, a∉signedPowerPreimage (p*q) (oddPart f) →
        ∃ d, blumTrial (p*q) f a.val.val=some d ∧ ProperFactor (p*q) d := by sorry
end ANTLocal.Ch10.BlumPower
