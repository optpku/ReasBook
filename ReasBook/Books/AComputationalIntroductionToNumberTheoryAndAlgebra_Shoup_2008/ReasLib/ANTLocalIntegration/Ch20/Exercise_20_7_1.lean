/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1
public import Mathlib.Data.ZMod.Basic
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Separating
/-- The factor family is part of the mathematical correctness specification,
never supplied to the algorithm as its already-computed answer. -/
def Factors {F : Type*} [Field F] {r : ℕ} (f : F[X]) (g : Fin r→F[X]) : Prop :=
  (∀ i, (g i).Monic ∧ Irreducible (g i)) ∧ Function.Injective g ∧ (∏ i,g i)=f
def SeparatingSet (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F]
    {r : ℕ} (f : F[X]) (g : Fin r→F[X]) (S : Finset F[X]) : Prop :=
  (∀ u∈S, u.degree<f.degree) ∧
  ∃ c : S→Fin r→K, (∀ u i, g i ∣ u.val-C (algebraMap K F (c u i))) ∧
    ∀ i j, i≠j → ∃ u, c u i≠c u j
noncomputable def splitAt {F : Type*} [Field F] (lam : F[X]) (a : F) (H : Finset F[X]) : Finset F[X] := by
  classical
  exact H.biUnion fun h ↦ let d := monicGCD (lam-C a) h
    if d=1 ∨ d=h then {h} else {d,h/d}
noncomputable def runSplitting {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (f : F[X]) (S : Finset F[X]) : Finset F[X] :=
  S.toList.foldl (fun H lam ↦
    (Finset.univ.toList : List (ZMod p)).foldl
      (fun H a ↦ splitAt lam (algebraMap (ZMod p) F a) H) H) {f}
theorem splitting_returns_exact_factors {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {r : ℕ} (f : F[X]) (g : Fin r→F[X]) (S : Finset F[X])
    (hr : 1<r) (hg : Factors f g) (hs : SeparatingSet (ZMod p) f g S) :
    runSplitting (p:=p) f S=Finset.univ.image g := by sorry
/-- Field-operation cost of the actual finite gcd/quotient loop. -/
theorem separating_factorization_program :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
        (r : ℕ) (f : F[X]) (g : Fin r→F[X]) (S : Finset F[X]),
        1<r → Factors f g → SeparatingSet (ZMod p) f g S →
        ∃ out : FieldRAM.Output F, Berlekamp.CompleteFactorization f out ∧
          ANTLocal.Ch17.Fast.OperationsWithin code
            (polynomialInput [p,S.card] (f::S.toList)) out (C*p*S.card*f.natDegree^2) := by sorry
end ANTLocal.Ch20.Separating
