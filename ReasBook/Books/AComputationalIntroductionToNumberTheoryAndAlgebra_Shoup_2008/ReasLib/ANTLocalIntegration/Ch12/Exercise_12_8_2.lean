/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exercise 12.8.2, §12.7 Notes. The second-edition errata correct the
printed `2 log p` on p. 357 (PDF p. 375) to `2(log p)^2`:
https://www.shoup.net/ntb/errata-v2.pdf

Apply the Bach bound in §10.5 to the subgroup of squares modulo an odd prime.
The least positive integer outside this subgroup is less than `p`: a nonzero
nonsquare has a representative in `1, ..., p - 1`. Thus the first bound in
§10.5, with constant 2 for an integer outside the subgroup, applies to the
least positive nonresidue. The constant 3 in §10.5 is the general bound when
the witness must also be a unit modulo a possibly composite modulus.
The Burgess exponent is `1 / (4 * sqrt e)`. The RAM conclusion uses binary
inputs. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch12

def DirichletGRH : Prop :=
  ∀ (N : ℕ) (hN : 0 < N),
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    ∀ (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2

def IsPositiveNonresidue (p a : ℕ) : Prop :=
  0 < a ∧ Nat.Coprime a p ∧ ¬ IsSquare (a : ZMod p)

def leastPositiveNonresidue (p : ℕ) : ℕ :=
  sInf {a : ℕ | IsPositiveNonresidue p a}

def burgessExponent : ℝ := 1 / (4 * Real.sqrt (Real.exp 1))

theorem grh_nonresidue_bound (hGRH : DirichletGRH)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    IsPositiveNonresidue p (leastPositiveNonresidue p) ∧
      (leastPositiveNonresidue p : ℝ) ≤ 2 * (Real.log (p : ℝ)) ^ 2 := by
  sorry

theorem burgess_nonresidue_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ P : ℕ,
      ∀ p : ℕ, p.Prime → P ≤ p → 2 < p →
        (leastPositiveNonresidue p : ℝ) ≤ C * (p : ℝ) ^ (burgessExponent + ε) := by
  sorry

theorem grh_deterministic_nonresidue_search (hGRH : DirichletGRH) :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C Cmem dmem : ℕ, 0 < C ∧
      ∀ p : ℕ, p.Prime → 2 < p →
        ANTLocal.IntRAM.ComputesWithin program [(p : ℤ)]
          [(leastPositiveNonresidue p : ℤ)]
          ((C : ℝ) * (ANTLocal.IntRAM.bitLength (p : ℤ) : ℝ) ^ 6) Cmem dmem := by
  sorry
end ANTLocal.Ch12
