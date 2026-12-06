/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_6

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Assumption_20_8_1_Problems

/-!
# Assumption 20.8.1: deterministic construction of irreducible polynomials over a finite field

Source passage (Shoup, §20.7 "Notes"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 564.






Here `F` is the finite field of §20 (characteristic `p`, order `q`). The two computational problems
and the source's reduction between them are owned by the reusable foundation
`Ch20.Assumption_20_8_1_Problems`: the problems
`FiniteFieldProblem.constructIrreducibleProblem F ℓ` and `FiniteFieldProblem.factorProblem F` are
`Ch11.Problem` owners over `F[X]`, and the source's reduction is the `Prop`-valued class
`FiniteFieldProblem.ConstructIrreducibleReducibleToFactor F ℓ`, whose field is the chapter's
`Ch11.DeterministicPolyTimeReducible` between them. That class is the assumed Shoup [94] result,
delivered by the canonical instance
`FiniteFieldProblem.constructIrreducibleReducibleToFactor_instance`. The remaining sentence of the
source — that the only known efficient methods are those for small `p` (Chistov [26], Semaev [88],
Shoup [94]) or under a generalization of the Riemann hypothesis (Adleman–Lenstra [4]) — is a
literature survey with no formal complexity statement, so it is not encoded as a theorem.
-/

open Polynomial

public section

universe u

namespace FiniteFieldProblem

-- Assumption 20.8.1, canonical anchors: the two §20.1 problems over the finite field `F` are
-- `Ch11.Problem` owners on `F[X]`, and the source's "deterministic, polynomial-time reducible"
-- relation is the chapter's existing owner `Ch11.DeterministicPolyTimeReducible`.
#check @FiniteFieldProblem.constructIrreducibleProblem
#check @FiniteFieldProblem.factorProblem
#check @Ch11.DeterministicPolyTimeReducible
#check @FiniteFieldProblem.ConstructIrreducibleReducibleToFactor

/-- Assumption 20.8.1: the problem of constructing an irreducible polynomial of given degree
over the finite field `F` is deterministic, polynomial-time reducible to the problem of factoring
polynomials over `F` (Shoup [94]). This is the source's substantive claim, stated as the chapter's
`Ch11.DeterministicPolyTimeReducible` from `constructIrreducibleProblem F ℓ` to `factorProblem F`.
The result is *assumed*, delivered by the canonical instance
`FiniteFieldProblem.constructIrreducibleReducibleToFactor_instance` and recovered here through
`FiniteFieldProblem.ConstructIrreducibleReducibleToFactor.spec`. -/
theorem assumption_20_8_1_reducibleToFactor (F : Type u) [Field F] [Fintype F] (ℓ : ℕ) :
    Ch11.DeterministicPolyTimeReducible
      (FiniteFieldProblem.constructIrreducibleProblem F ℓ).isInstance
      (FiniteFieldProblem.factorProblem F).isInstance
      (FiniteFieldProblem.constructIrreducibleProblem F ℓ).len :=
  sorry

end FiniteFieldProblem

end

-- Anchor checks for the reusable owner namespace this item exposes.
#check @FiniteFieldProblem.constructIrreducibleReducibleToFactor_iff
#check @FiniteFieldProblem.constructIrreducibleReducibleToFactor_ofReduction
#check @FiniteFieldProblem.constructIrreducibleReducibleToFactor_instance

@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal
namespace ANTLocal.Ch20.IrreducibleReduction
open Deterministic PrimeRootReduction

def FactorOracle {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (h : (ZMod p)[X]) (hh : h.Monic) (e : F≃ₐ[ZMod p] AdjoinRoot h)
    (oracle : List ℤ → List ℤ) : Prop :=
  ∀ f : F[X], f.Monic → 0 < f.natDegree →
    ∃ factors : List (F[X] × ℕ), Factorization f factors ∧
      oracle (IntRAM.serialize (polynomialWords h hh e f)) =
        IntRAM.serialize (factorizationWords h hh e factors)

def CallsAreFactorizationInputs {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (h : (ZMod p)[X]) (hh : h.Monic) (e : F≃ₐ[ZMod p] AdjoinRoot h)
    (code : RandomIntRAM.Program) (oracle : List ℤ→List ℤ) (input : List ℤ) : Prop :=
  ∀ fuel s, s ∈ (RandomIntRAM.run code (oracleFamily oracle) input fuel).support →
    s.status = .running → ∀ start length output,
      code.getD s.core.pc (.deterministic .halt) = .oracle 0 start length output →
      ∃ a l b : ℤ, ∃ f : F[X], f.Monic ∧ 0 < f.natDegree ∧
        IntRAM.read s.core.memory start = some a ∧ IntRAM.read s.core.memory length = some l ∧
        IntRAM.read s.core.memory output = some b ∧ 0 ≤ a ∧ 0 ≤ l ∧ 0 ≤ b ∧
        (List.range l.toNat).map (fun i ↦ s.core.memory (a.toNat+i)) =
          IntRAM.serialize (polynomialWords h hh e f)

/-- A deterministic oracle reduction returning the encoded polynomial.
The code receives the field presentation and output degree. Its only
oracle is the actual polynomial factorization task over that field. -/
theorem irreducible_construction_reduces_to_factoring :
    ∃ (code : RandomIntRAM.Program) (C d K D : ℕ), 0 < C ∧ OnlyPrimeRootCalls code ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
        (h : (ZMod p)[X]) (hh : h.Monic) (e : F≃ₐ[ZMod p] AdjoinRoot h) (ell : ℕ),
        Irreducible h → 0 < h.natDegree → 0 < ell →
        ∀ oracle, FactorOracle h hh e oracle →
          let input := [(p:ℤ),(h.natDegree:ℤ),(ell:ℤ)] ++
            (polynomialCoefficients h).map (fun a ↦ (a.val:ℤ))
          CallsAreFactorizationInputs h hh e code oracle input ∧
          RandomIntRAM.ExpectedOracleWithin code (oracleFamily oracle) input
            (fun out ↦ ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = ell ∧
              out = polynomialWords h hh e f)
            (C*(ell+h.natDegree+Nat.size p+1)^d) K D := by sorry
end ANTLocal.Ch20.IrreducibleReduction
