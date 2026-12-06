/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_1_1_Ipt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

/-!
# Algorithm 20.1.1: Algorithm IPT, testing irreducibility over a finite field

Labeled statement entry for the pipeline item `Algorithm 20.1.1` (Algorithm IPT of Shoup,
*A Computational Introduction to Number Theory and Algebra*, §20.1 "Tests for and constructing
irreducible polynomials"). On input a monic `f ∈ F[X]` of degree `ℓ > 0` over the finite field
`F` with `q = |F|`, Algorithm IPT computes

`h ← X mod f`
`for k ← 1 to ⌊ℓ/2⌋ do`
`  h ← h^q mod f`
`  if gcd(h - X, f) ≠ 1 then return false`
`return true`

The concrete sequential loop is owned by the directly importable foundation module
`Ch20.Algorithm_20_1_1_Ipt`: `Ipt.init` is `h ← X mod f`, `Ipt.test` (with companion
`Ipt.test_eq_true_iff`) is the literal `gcd(h - X, f) ≠ 1` test, `Ipt.step` performs one
`h ← h^q mod f` update followed by that test, `Ipt.state` runs the finite loop, and `Ipt.IsIpt`
is the executable verdict.

The loop state `Ipt.State` records a three-way outcome: no verdict while running,
`some false` after `return false` (a firing test `gcd(h - X, f) ≠ 1`), and `some true` after all
of the source's tests `k = 1, …, ⌊ℓ/2⌋` have run without firing (`return true`). The loop runs
exactly those tests via `Ipt.state (Ipt.iterations f)`, where `Ipt.iterations f = Ipt.tests f + 1`.
The source's claim that the returned Boolean is exactly
"`f` is irreducible" is `Ipt.isIpt_iff_irreducible`, stated under the source's hypotheses
`f.Monic` and `0 < f.natDegree`, and the refusal of `false` when no literal test fires at the
loop's emitted values is `Ipt.isIpt_eq_true_of_coprime`. `Ipt.instDecidableEqOfFintype` recovers
decidable equality of `F` from `[Fintype F]`, so `Ipt.IsIpt f` needs no explicit
`[DecidableEq F]` plumbing at use sites.
-/

@[expose] public section

open Ipt Polynomial ANTLocal.Computation

/- Algorithm 20.1.1 (Algorithm IPT): `Ipt.IsIpt f` is the source's executable loop on
`f ∈ F[X]`, and `Ipt.isIpt_iff_irreducible` is its correctness statement, under the source's
hypotheses that `f` is monic of positive degree, characterizing the `true` verdict as
irreducibility of `f`. -/
#check @Ipt.IsIpt
#check @Ipt.isIpt_iff_irreducible

/- Supplementary companions, not part of the labeled entry: the loop bound and the literal gcd
test, the degree-one conclusion, the no-firing-test conclusion, and the loop-state constructor. -/
#check @Ipt.iterations
#check @Ipt.test_eq_true_iff
#check @Ipt.isIpt_of_natDegree_eq_one
#check @Ipt.isIpt_eq_true_of_coprime
#check @Ipt.State.ofLoop

/-- A finite field program computes the Boolean result of the actual IPT loop. -/
theorem ipt_field_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (f : F[X]), f.Monic → 0 < f.natDegree →
        ∃ out : FieldRAM.Output F,
          out.naturals = [if Ipt.IsIpt f then 1 else 0] ∧ out.fields = [] ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C * f.natDegree^3 * Nat.size (Fintype.card F)) (C * (f.natDegree+1)) := by sorry

end
