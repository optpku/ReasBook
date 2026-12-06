/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import Mathlib.Algebra.Polynomial.Splits
@[expose] public section
open scoped Classical ENNReal
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.PrimeRootReduction
/-- Each minimal polynomial is the product of distinct linear factors whose
roots lie in the prime subfield, not merely in the ambient finite field. -/
theorem minimal_polynomials_split_over_prime_field {p : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F] {r : ℕ}
    (f : F[X]) (g : Fin r→F[X]) (S : Finset F[X])
    (hr : 1<r) (hg : Separating.Factors f g)
    (hs : Separating.SeparatingSet (ZMod p) f g S) :
    ∀ u : S, ∃ roots : Finset (ZMod p),
      minpoly F (AdjoinRoot.mk f u.val)=
        ∏ a∈roots, (X-C (algebraMap (ZMod p) F a)) := by sorry
def RootFamily {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (f : F[X]) (S : Finset F[X])
    (roots : S→Finset (ZMod p)) : Prop :=
  ∀ u, minpoly F (AdjoinRoot.mk f u.val)=
    ∏ a∈roots u, (X-C (algebraMap (ZMod p) F a))
noncomputable def suppliedRootFields {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (S : Finset F[X]) (roots : S→Finset (ZMod p)) : List F :=
  ((Finset.univ.toList : List S).map fun u ↦
    (roots u).toList.map (algebraMap (ZMod p) F)).flatten
noncomputable def suppliedRootLengths {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (S : Finset F[X]) (roots : S→Finset (ZMod p)) : List ℕ :=
  (Finset.univ.toList : List S).map fun u ↦ (roots u).card
/-- Given S and its actual prime-subfield roots, deterministic gcd refinement
has polynomial field cost independent of enumerating all p constants. -/
theorem factor_from_supplied_roots :
    ∃ (code : FieldRAM.Program) (C d : ℕ), 0<C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
        (r : ℕ) (f : F[X]) (g : Fin r→F[X]) (S : Finset F[X])
        (roots : S→Finset (ZMod p)),
        1<r → Separating.Factors f g → Separating.SeparatingSet (ZMod p) f g S →
        RootFamily f S roots →
        ∃ out : FieldRAM.Output F, Berlekamp.CompleteFactorization f out ∧
          ANTLocal.Ch17.Fast.OperationsWithin code
            ⟨(polynomialInput [p,S.card] (f::S.toList)).naturals++suppliedRootLengths S roots,
              (polynomialInput [p,S.card] (f::S.toList)).fields++suppliedRootFields S roots⟩ out
            (C*(S.card+f.natDegree+1)^d) := by sorry
noncomputable def primePolynomialWords {p : ℕ} (f : (ZMod p)[X]) : List ℤ :=
  (f.natDegree+1:ℕ)::(polynomialCoefficients f).map (fun a ↦ (a.val:ℤ))
/-- Authorized target problem oracle: only roots of genuinely split prime-field
polynomials. Requests AND answers are complete binary arrays; no giant word,
factorization result, semantic output or arbitrary answer is supplied free. -/
def RootOracle (p : ℕ) [Fact p.Prime] (oracle : List ℤ→List ℤ) : Prop :=
  ∀ q : (ZMod p)[X], q.Monic → q.Splits →
    ∃ roots : Finset (ZMod p), (∀ a, a∈roots ↔ q.eval a=0) ∧
      oracle (IntRAM.serialize (primePolynomialWords q))=
        IntRAM.serialize ((roots.toList).map fun a ↦ (a.val:ℤ))
def OnlyPrimeRootCalls (code : RandomIntRAM.Program) : Prop := ∀ i∈code,
  match i with
  | .deterministic _ => True
  | .bit _ => False
  | .oracle key _ _ _ => key=0
def oracleFamily (oracle : List ℤ→List ℤ) : RandomIntRAM.Oracles :=
  fun key request ↦ if key=0 then oracle request else []
/-- This checks every ACTUAL reachable request before a call: the program may
not query any different task, even if a supplied function answers it. -/
def CallsAreSplitPrimePolynomials (p ell : ℕ) [Fact p.Prime]
    (code : RandomIntRAM.Program) (oracle : List ℤ→List ℤ) (input : List ℤ) : Prop :=
  ∀ fuel s, s∈(RandomIntRAM.run code (oracleFamily oracle) input fuel).support →
    s.status=.running → ∀ start length output,
      code.getD s.core.pc (.deterministic .halt)=.oracle 0 start length output →
      ∃ a l b : ℤ, ∃ q : (ZMod p)[X],
        IntRAM.read s.core.memory start=some a ∧ IntRAM.read s.core.memory length=some l ∧
        IntRAM.read s.core.memory output=some b ∧ 0≤a ∧ 0≤l ∧ 0≤b ∧
        (List.range l.toNat).map (fun i ↦ s.core.memory (a.toNat+i))=
          IntRAM.serialize (primePolynomialWords q) ∧
        q.Monic ∧ q.Splits ∧ q.natDegree≤ell
/-- The final source sentence (printed Exercise20.20): a deterministic
polynomial-time Turing reduction. Bit instructions are excluded. Every root
query is valid and degree<=ell; all other work and request/response lengths
are charged by the real finite oracle-RAM execution. Returning all roots is
equivalent to repeated single-root calls, at most the degree many times. -/
theorem deterministic_reduction_to_prime_field_roots :
    ∃ (code : RandomIntRAM.Program) (C D S d : ℕ), OnlyPrimeRootCalls code ∧ 0<C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
        (h : (ZMod p)[X]) (hh : h.Monic) (e : F≃ₐ[ZMod p] AdjoinRoot h) (f : F[X]),
        Irreducible h → 0<h.natDegree → f.Monic → 0<f.natDegree →
        ∀ oracle : List ℤ→List ℤ, RootOracle p oracle →
          CallsAreSplitPrimePolynomials p f.natDegree code oracle (Deterministic.factorInput h hh e f) ∧
          RandomIntRAM.ExpectedOracleWithin code (oracleFamily oracle)
            (Deterministic.factorInput h hh e f)
            (fun out ↦ ∃ a : List (F[X]×ℕ), Deterministic.Factorization f a ∧
              out=Deterministic.factorizationWords h hh e a)
            (C*(f.natDegree+h.natDegree+Nat.size p+1)^D) S d := by sorry
end ANTLocal.Ch20.PrimeRootReduction
