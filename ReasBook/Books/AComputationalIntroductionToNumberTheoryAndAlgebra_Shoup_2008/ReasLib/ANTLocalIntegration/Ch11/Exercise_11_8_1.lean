/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog

/-!
# Computing modular square roots (Shoup, §11.12, Exercise 11.8.1)

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 360.




See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 360. Lean references include `Ch2.Proposition_2_8_1`.






Statements only; the proof body is `:= sorry`.
-/

@[expose] public section

namespace ZMod

/-- Exercise 11.8.1 (source §11.12): for any modulus `n`, a quadratic residue `a` modulo `n`
admits an integer `b` with `a ≡ b ^ 2 (mod n)`, i.e. a square root `IsSquareRoot n b a` in the
sense of `Ch2.Proposition_2_8_1`. This is the witness-carrying computation problem of the source,
stated for arbitrary `n`; the prime/factorization clause of the source concerns algorithm
efficiency only. -/
theorem quadraticResidue_has_squareRoot (n : ℕ) (a : ℤ) (h : QuadraticResidue n a) :
    ∃ b : ℤ, IsSquareRoot n b a :=
  sorry

end ZMod

end

-- Canonical-reuse anchors for Exercise 11.8.1: the quadratic-residue owner, the square-root witness
-- relation, and their existential bridge.
#check ZMod.QuadraticResidue
#check ZMod.IsSquareRoot
#check ZMod.QuadraticResidue.iff_exists_sq
#check ZMod.QuadraticResidue.iff_exists_isSquareRoot

@[expose] public section
open scoped ENNReal

namespace AntStatements.Ch11
open ANTLocal.RandomIntRAM

/-- Printed Chapter 12 introduction. The inputs supply the complete prime
factorization of the modulus, including its prime-power exponents. -/
theorem modularSquareRoot_from_factorization :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (n : ℕ) (a : ℤ) (f : List (ℕ × ℕ)), 0 < n → ZMod.QuadraticResidue n a →
        (f.map Prod.fst).Nodup → (∀ t ∈ f, t.1.Prime ∧ 0 < t.2) →
        (f.map (fun t => t.1 ^ t.2)).prod = n →
        ExpectedWithin program ([(n : ℤ), a] ++ sourceFactorizationEncoding f)
          (fun out => ∃ b : ℤ, out = [b] ∧ ZMod.IsSquareRoot n b a)
          (K * (n.size + a.natAbs.size + 1)^e : ℝ≥0∞) C d :=
  sorry

end AntStatements.Ch11
end
