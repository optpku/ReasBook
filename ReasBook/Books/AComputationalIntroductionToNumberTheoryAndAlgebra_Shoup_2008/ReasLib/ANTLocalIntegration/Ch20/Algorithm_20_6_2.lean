/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp
noncomputable def splitter (F : Type*) [Field F] [Fintype F] : F[X] :=
  if ringChar F = 2 then binaryTracePolynomial (Nat.log 2 (Fintype.card F)) 1
  else X^((Fintype.card F-1)/2)-1
/-- Actual source input: canonical representatives of a basis, not an assumed
factorization or a precomputed sequence of good random choices. -/
def ValidBasis {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) : Prop :=
  ∃ b : Module.Basis (Fin r) F (fixedSubalgebra f),
    ∀ i, (g i).degree<f.degree ∧ AdjoinRoot.mk f (g i)=(b i : AdjoinRoot f)
noncomputable def samplePolynomial {F : Type*} [Field F] {r : ℕ}
    (g : Fin r → F[X]) (c : Fin r → F) : F[X] := ∑ i, C (c i)*g i
noncomputable def b2Iteration {F : Type*} [Field F] [Fintype F]
    (g : F[X]) (H : Finset F[X]) : Finset F[X] := by
  classical
  exact H.biUnion fun h ↦
    let d := monicGCD (((splitter F).comp (g%ₘh))%ₘh) h
    if d=1 ∨ d=h then {h} else {d,h/d}
noncomputable def b2Trace {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (draws : ℕ → Fin r → F) : ℕ → Finset F[X]
  | 0 => {f}
  | n+1 => let H := b2Trace f g draws n
           if H.card<r then b2Iteration (samplePolynomial g (draws n)) H else H
def CompleteFactorization {F : Type*} [Field F] (f : F[X]) (out : FieldRAM.Output F) : Prop :=
  ∃ factors : List (F[X]×ℕ), factorizationOutput out factors ∧
    (∀ z∈factors, z.1.Monic ∧ Irreducible z.1 ∧ z.2=1) ∧
    factors.Pairwise (fun a b ↦ a.1≠b.1) ∧ (factors.map Prod.fst).prod=f
theorem b2_invariants {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (f : F[X]) (g : Fin r → F[X]) (hf : f.Monic) (hs : Squarefree f)
    (hp : 0<f.natDegree) (hb : ValidBasis f g) (draws : ℕ→Fin r→F) (n : ℕ) :
    (∏ h∈b2Trace f g draws n, h)=f ∧ (b2Trace f g draws n).card≤r ∧
    (∀ h∈b2Trace f g draws n, h.Monic ∧ Squarefree h ∧ 0<h.natDegree) ∧
    (∀ a∈b2Trace f g draws n, ∀ b∈b2Trace f g draws n, a≠b → IsCoprime a b) ∧
    ((b2Trace f g draws n).card=r → ∀ h∈b2Trace f g draws n, Irreducible h) := by sorry
/-- Independent uniform field samples are actual instructions of a finite
program; the number of irreducible factors is discovered by the input basis. -/
theorem b2_finite_program :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r→F[X]),
        f.Monic → Squarefree f → 0<f.natDegree → ValidBasis f g →
          RandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f::List.ofFn g))
            (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := by sorry

/-- Includes the source charge of one field operation per random draw. -/
theorem b2_finite_program_counted :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (r : ℕ) (f : F[X]) (g : Fin r→F[X]),
        f.Monic → Squarefree f → 0<f.natDegree → ValidBasis f g →
          CountedRandomFieldRAM.LasVegasWithin code
            (polynomialInput [Fintype.card F,r] (f::List.ofFn g))
            (CompleteFactorization f)
            (C*max 1 r*f.natDegree^2*max 1 (Nat.size (Fintype.card F)))
            (C*(f.natDegree+1)^2) := by sorry
end ANTLocal.Ch20.Berlekamp
