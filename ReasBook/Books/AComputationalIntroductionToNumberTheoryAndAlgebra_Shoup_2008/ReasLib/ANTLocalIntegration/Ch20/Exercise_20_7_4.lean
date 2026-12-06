/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Deterministic
/-- Complete factorization includes multiplicities, after SFD and DDF. -/
def Factorization {F : Type*} [Field F] (f : F[X]) (a : List (F[X]×ℕ)) : Prop :=
  (∀ z∈a, z.1.Monic ∧ Irreducible z.1 ∧ 0<z.2) ∧
    a.Pairwise (fun z t ↦ z.1≠t.1) ∧ (a.map (fun z ↦ z.1^z.2)).prod=f
/-- Explicit field-operation estimate: B1/SFD/DDF plus trace-basis separation
and all p prime-field constants. The given field basis is ordinary input. -/
theorem deterministic_field_factorization :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0<C ∧
      ∀ (p w : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
        [Algebra (ZMod p) F] (eps : Module.Basis (Fin w) (ZMod p) F) (f : F[X]),
        0<w → f.Monic → 0<f.natDegree →
        ∃ (out : FieldRAM.Output F) (a : List (F[X]×ℕ)),
          Factorization f a ∧ factorizationOutput out a ∧
          FieldRAM.ComputesWithWorkspace code
            ⟨(polynomialInput [p,w] [f]).naturals,
              List.ofFn eps++(polynomialInput [p,w] [f]).fields⟩ out
            (C*(f.natDegree+1)^3*(w+1)*(p+(w+1)*Nat.size p))
            (C*(f.natDegree+w+1)^2) := by sorry
/-- Standard explicit finite-field representation F=Fp[T]/h. All coordinates
and all integer metadata are binary-serialized by IntRAM; no giant input word
or field operation is supplied for free in the bit/RAM-time theorem below. -/
noncomputable def fieldWords {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (h : (ZMod p)[X]) (hh : h.Monic)
    (e : F≃ₐ[ZMod p] AdjoinRoot h) (a : F) : List ℤ :=
  List.ofFn fun j : Fin h.natDegree ↦
    (((AdjoinRoot.modByMonicHom hh (e a)).coeff j.val).val : ℤ)
noncomputable def polynomialWords {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (h : (ZMod p)[X]) (hh : h.Monic)
    (e : F≃ₐ[ZMod p] AdjoinRoot h) (f : F[X]) : List ℤ :=
  (f.natDegree+1:ℕ)::(List.ofFn fun i : Fin (f.natDegree+1) ↦ fieldWords h hh e (f.coeff i.val)).flatten
noncomputable def factorizationWords {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (h : (ZMod p)[X]) (hh : h.Monic)
    (e : F≃ₐ[ZMod p] AdjoinRoot h) (a : List (F[X]×ℕ)) : List ℤ :=
  (a.length:ℕ)::a.flatMap (fun z ↦ (z.2:ℤ)::polynomialWords h hh e z.1)
noncomputable def factorInput {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (h : (ZMod p)[X]) (hh : h.Monic)
    (e : F≃ₐ[ZMod p] AdjoinRoot h) (f : F[X]) : List ℤ :=
  [(p:ℤ),(h.natDegree:ℤ)]++(polynomialCoefficients h).map (fun a ↦ (a.val:ℤ))++polynomialWords h hh e f
/-- A conservative detailed total-time estimate, p times a polynomial in the
binary input size, including field arithmetic and coordinate conversion. -/
theorem deterministic_binary_factorization :
    ∃ (code : IntRAM.Program) (C S d : ℕ), 0<C ∧
      ∀ (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
        (h : (ZMod p)[X]) (hh : h.Monic) (e : F≃ₐ[ZMod p] AdjoinRoot h) (f : F[X]),
        Irreducible h → 0<h.natDegree → f.Monic → 0<f.natDegree →
        ∃ a : List (F[X]×ℕ), Factorization f a ∧
          IntRAM.ComputesWithin code (factorInput h hh e f) (factorizationWords h hh e a)
            (C*p*(f.natDegree+1)^3*(h.natDegree+1)^4*(Nat.size p+1)^4) S d := by sorry
end ANTLocal.Ch20.Deterministic
