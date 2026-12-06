/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_1
public import Mathlib.LinearAlgebra.Basis.Defs
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Separating
noncomputable def tracePolynomial {p w : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (f : F[X]) (eps : Module.Basis (Fin w) (ZMod p) F)
    (j : Fin w) (lam : F[X]) : F[X] :=
  (∑ i∈Finset.range w, (C (eps j)*lam)^(p^i))%ₘf
noncomputable def traceFamily {p w : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (f : F[X]) (eps : Module.Basis (Fin w) (ZMod p) F)
    (S : Finset F[X]) : List F[X] :=
  (List.ofFn fun j : Fin w ↦ S.toList.map (tracePolynomial f eps j)).flatten
noncomputable def traceSet {p w : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (f : F[X]) (eps : Module.Basis (Fin w) (ZMod p) F)
    (S : Finset F[X]) : Finset F[X] := (traceFamily f eps S).toFinset
theorem traces_separate_over_prime_field {p w : ℕ} [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] {r : ℕ}
    (f : F[X]) (g : Fin r→F[X]) (eps : Module.Basis (Fin w) (ZMod p) F)
    (S : Finset F[X]) (hr : 1<r) (hg : Factors f g) (hs : SeparatingSet F f g S) :
    SeparatingSet (ZMod p) f g (traceSet f eps S) := by sorry
/-- PDF physical page563/book545 has O(s ell² lenp*w*(w-1)).
For an arbitrary supplied basis and w=1, the displayed S' is {eps_0*lam};
scaling need not be a copy. Hence its omitted O(s ell) term is restored by
max1(w-1). For w>=2 the literal source bound is recovered exactly. The original
reference is preserved. A canonical eps_0=1 would separately avoid this scaling. -/
theorem compute_traces_with_boundary_term :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (p w : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
        [Algebra (ZMod p) F] (f : F[X]) (eps : Module.Basis (Fin w) (ZMod p) F)
        (S : Finset F[X]), 0<w → f.Monic → 0<f.natDegree →
        (∀ lam∈S, lam.degree<f.degree) →
        ∃ out : FieldRAM.Output F,
          out.naturals=(traceFamily f eps S).map (fun g ↦ g.natDegree+1) ∧
          out.fields=((traceFamily f eps S).map polynomialCoefficients).flatten ∧
          ANTLocal.Ch17.Fast.OperationsWithin code
            ⟨(polynomialInput [p,w,S.card] (f::S.toList)).naturals,
              List.ofFn eps++(polynomialInput [p,w,S.card] (f::S.toList)).fields⟩ out
            (C*S.card*f.natDegree^2*max 1 (Nat.size p)*w*max 1 (w-1)) := by sorry
theorem compute_traces_original_regime :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (p w : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
        [Algebra (ZMod p) F] (f : F[X]) (eps : Module.Basis (Fin w) (ZMod p) F)
        (S : Finset F[X]), 2≤w → f.Monic → 0<f.natDegree →
        (∀ lam∈S, lam.degree<f.degree) →
        ∃ out : FieldRAM.Output F,
          out.naturals=(traceFamily f eps S).map (fun g ↦ g.natDegree+1) ∧
          out.fields=((traceFamily f eps S).map polynomialCoefficients).flatten ∧
          ANTLocal.Ch17.Fast.OperationsWithin code
            ⟨(polynomialInput [p,w,S.card] (f::S.toList)).naturals,
              List.ofFn eps++(polynomialInput [p,w,S.card] (f::S.toList)).fields⟩ out
            (C*S.card*f.natDegree^2*max 1 (Nat.size p)*w*(w-1)) := by sorry
end ANTLocal.Ch20.Separating
