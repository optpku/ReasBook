/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Theorem_20_5_4

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Size

/-!
# Running time of the Cantor–Zassenhaus factoring algorithm

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 564.





The concrete cost owner is `EdFComplexity.cantorZassenhausOps`, and the source's asymptotic claim
is recorded as `EdFComplexity.cantorZassenhausOps_isBigO`.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- The expected number of operations in `F` used by a straightforward implementation of the
Cantor–Zassenhaus algorithm with fast polynomial arithmetic on an input of degree `ℓ`, where
`lenq` is the bit length of the field size `q = |F|`: `(max ℓ 1) ^ ω · lenq` for an exponent
`ω ≥ 0`. The `max ℓ 1` keeps the real power meaningful at `ℓ = 0`. -/
noncomputable def cantorZassenhausOps (ℓ lenq : ℕ) (ω : ℝ) : ℝ :=
  (max ℓ 1 : ℝ) ^ ω * (lenq : ℝ)

/-- Definitional companion for `cantorZassenhausOps`: the operation count is the product of
`(max ℓ 1) ^ ω` and the bit length `lenq` of the field size. -/
theorem cantorZassenhausOps_def (ℓ lenq : ℕ) (ω : ℝ) :
    cantorZassenhausOps ℓ lenq ω = (max ℓ 1 : ℝ) ^ ω * (lenq : ℝ) := sorry

/-- The Cantor–Zassenhaus operation count is nonnegative for a nonnegative exponent. -/
theorem cantorZassenhausOps_nonneg (ℓ lenq : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ cantorZassenhausOps ℓ lenq ω := sorry

/-- Remark 20.8.3. A straightforward implementation of the Cantor–Zassenhaus algorithm using fast
polynomial arithmetic uses an expected number of `O(ℓ^(2 + o(1)) len q)` operations in `F`.

Here `lenq` is the bit length of the (fixed) field size `q = |F|`, `ε` is a subpolynomial exponent
with `ε = o(1)` as `ℓ → ∞`, and `ops : ℕ → ℝ` models the expected number of operations in `F` of
the source's implementation. If `ops` is eventually the cost
`cantorZassenhausOps ℓ lenq (2 + ε ℓ) = (max ℓ 1) ^ (2 + ε ℓ) · lenq`, then `ops` is
`O(ℓ^(2 + o(1)) · len q)`, i.e. big-O against the same slowly varying exponent
`2 + ε ℓ` on both sides. -/
theorem cantorZassenhausOps_isBigO (lenq : ℕ) {ε : ℕ → ℝ}
    (hε : ε =o[Filter.atTop] (fun _ ↦ (1 : ℝ))) {ops : ℕ → ℝ}
    (hops : ∀ᶠ ℓ in Filter.atTop, ops ℓ = cantorZassenhausOps ℓ lenq (2 + ε ℓ)) :
    ops =O[Filter.atTop] (fun ℓ : ℕ ↦ (max ℓ 1 : ℝ) ^ (2 + ε ℓ) * (lenq : ℝ)) := sorry

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20
theorem cantor_zassenhaus_fast_polynomial_arithmetic :
    ∃ code : RandomFieldRAM.Program, ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (F : Type*) [Field F] [Fintype F], ∀ f : F[X],
        f.Monic → 0 < f.natDegree → N ≤ f.natDegree →
        CountedRandomFieldRAM.Within code (polynomialInput [Fintype.card F] [f])
          (FullFactorization f)
          (ENNReal.ofReal (C*Real.rpow f.natDegree (2+ε)*Nat.size (Fintype.card F))) := by sorry
end ANTLocal.Ch20
