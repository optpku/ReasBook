/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_4_1
/-! The one-power Blum split trial is explicit in blumTrial. Uniform
sampling is from 1,...,n−1 (the source's Z_n^+), excluding zero; otherwise a
nonunit gcd could incorrectly return the trivial divisor n. -/
@[expose] public section
namespace ANTLocal.Ch10.BlumSplit
open ANTLocal.ExponentFactoring
theorem blum_trial_sound (p q f a : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p≠q) (ha : 1≤a) (han : a<p*q) (d : ℕ)
    (hd : blumTrial (p*q) f a=some d) : ProperFactor (p*q) d := by sorry
theorem blum_success_half (p q f : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q)
    (hp3 : p%4=3) (hq3 : q%4=3) (hf : 0<f) (hlambda : reducedTotient (p*q)∣f) :
    p*q-1 ≤ 2*(blumSuccessfulBases (p*q) f).card := by sorry
end ANTLocal.Ch10.BlumSplit
