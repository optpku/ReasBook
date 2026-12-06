/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.StandardField
noncomputable def element {p w : ℕ} (H : (ZMod p)[X]) (a : Fin w → ZMod p) : AdjoinRoot H :=
  AdjoinRoot.mk H (∑ j, Polynomial.monomial j.val (a j))
noncomputable def polynomial {p w : ℕ} (H : (ZMod p)[X])
    (a : List (Fin w → ZMod p)) : (AdjoinRoot H)[X] :=
  ∑ i ∈ Finset.range a.length, Polynomial.monomial i (element H (a[i]?.getD 0))
noncomputable def input {p w : ℕ} (H : (ZMod p)[X])
    (a : List (Fin w → ZMod p)) : List ℤ :=
  [(p:ℤ),(w:ℤ),(a.length:ℤ)] ++
    (polynomialCoefficients H).map (fun c ↦ (c.val:ℤ)) ++
      (a.map (fun v ↦ List.ofFn (fun j ↦ (v j).val))).flatten.map Int.ofNat
/-- The standard finite field is F_p[X]/(H), with H monic irreducible of degreew.
All integer inputs are binary-serialized by IntRAM; no large scalar is a free word. -/
theorem irreducibility_test_bit_ram_time :
    ∃ (code : ANTLocal.IntRAM.Program) (C K D : ℕ), 0 < C ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (H : (ZMod p)[X])
        (a : List (Fin w → ZMod p)),
        H.Monic → Irreducible H → H.natDegree=w → 0 < w →
        (polynomial H a).Monic → 0 < (polynomial H a).natDegree →
        a.length=(polynomial H a).natDegree+1 →
        ∃ out : List ℤ,
          ((out=[1] ∧ Irreducible (polynomial H a)) ∨
            (out=[0] ∧ ¬ Irreducible (polynomial H a))) ∧
          ANTLocal.IntRAM.ComputesWithin code (input H a) out
            (C*(polynomial H a).natDegree^3*(Nat.size (p^w))^3) K D := by sorry
end ANTLocal.Ch20.StandardField
