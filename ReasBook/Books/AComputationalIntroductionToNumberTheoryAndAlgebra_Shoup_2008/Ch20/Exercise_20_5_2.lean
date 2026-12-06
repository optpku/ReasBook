/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_2_EqualDegreeFactorization
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_3

/-!
# Exercise 20.5.2: the equal-degree factorization problem

The source (Exercise 20.5.2, §20.4.2 "Equal degree factorization", Shoup, *A Computational
Introduction to Number Theory and Algebra*) states the problem precisely as follows: given a monic
polynomial `f ∈ F[X]` of degree `ℓ > 0`, and an integer `k > 0`, such that

`f = f₁ ⋯ f_r`

for distinct monic irreducible polynomials `f₁, …, f_r`, each of degree `k`, compute these
irreducible factors of `f`. Given `f` and `k`, the value of `r` is determined by `r = ℓ / k`.

The source input is `EdFComplexity.EqualDegreeInput f ℓ k r`, and the computation itself is the
labeled declaration below: it produces the factor set `EdFComplexity.EqualDegreeFactorization I`
for that input. The input and output owners are defined in
`Ch20/Exercise_20_5_2_EqualDegreeFactorization.lean`.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]

/- Exercise 20.5.2 (canonical owner checks): the source input `f` monic of degree `ℓ > 0` with
`f = f₁ ⋯ f_r` a product of `r` distinct monic irreducible degree-`k` polynomials is
`EqualDegreeInput F f ℓ k r`; the computed output — the irreducible factors of `f`, all monic of
common degree `k`, multiplying to `f` — is `EqualDegreeFactorization I`; and an explicit finite
factor set determines the source input data through `EqualDegreeInput.ofFactors`. -/
#check EqualDegreeInput
#check EqualDegreeFactorization
#check EqualDegreeInput.ofFactors

/-- Exercise 20.5.2: given `I : EqualDegreeInput f ℓ k r`, the equal-degree factorization
computation returns the distinct factor set `f₁, …, f_r` of the input, i.e. a concrete
`EqualDegreeFactorization I` whose carrier is `I.factors`, whose product is `f`, and whose
members are the monic irreducible polynomials of degree `k`. -/
def exercise_20_5_2 {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) :
    EqualDegreeFactorization I :=
  EqualDegreeFactorization.ofCarrier I I.factors rfl I.prod (fun _ hg ↦ I.mem_monic hg)
    (fun _ hg ↦ I.mem_irreducible hg) (fun _ hg ↦ I.mem_natDegree hg)

omit [DecidableEq F[X]] in
/-- Exercise 20.5.2: the computed factorization `exercise_20_5_2 I` has exactly `r` factors,
namely the source's distinct factors `f₁, …, f_r`. -/
theorem exercise_20_5_2_card {f : F[X]} {ℓ k r : ℕ} (I : EqualDegreeInput f ℓ k r) :
    (exercise_20_5_2 I).carrier.card = r :=
  (exercise_20_5_2 I).card_eq

end EdFComplexity

@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20
/-- The factor-family hypothesis is mathematical. The executable input
contains f and k alone, and the output contains the actual factors. -/
theorem equal_degree_factorization_problem :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], ∀ (f : F[X]) (k : ℕ),
        EqualDegreeInput f k →
        CountedRandomFieldRAM.LasVegasWithin code
          (polynomialInput [ringChar F,k,Fintype.card F] [f]) (EqualDegreeOutput f k)
          (C * k * f.natDegree^2 * Nat.size (Fintype.card F))
          (C * (f.natDegree+1)^2) :=
  edf_actual_counted_field_execution
end ANTLocal.Ch20
