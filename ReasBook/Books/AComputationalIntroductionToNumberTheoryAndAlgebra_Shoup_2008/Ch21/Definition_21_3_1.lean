/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_3_Setup
/-! The cyclic polynomial algebra E and its canonical degree<r representatives.
No irreducibility of X^r−1 is assumed: E is usually not a field. -/
@[expose] public section
namespace ANTLocal.Ch21
open Polynomial
noncomputable def modulus (p r : ℕ) : (ZMod p)[X] := X^r-1
abbrev E (p r : ℕ) := AdjoinRoot (modulus p r)
noncomputable def ξ (p r : ℕ) : E p r := AdjoinRoot.root (modulus p r)
theorem canonical_representatives (p r : ℕ) [Fact p.Prime] (hr : 0<r) (α : E p r) :
    ∃! g : (ZMod p)[X], g.natDegree<r ∧ AdjoinRoot.mk (modulus p r) g=α := by sorry
theorem zero_iff_divides (p r : ℕ) (g : (ZMod p)[X]) :
    AdjoinRoot.mk (modulus p r) g=0 ↔ modulus p r ∣ g := by sorry
theorem generator_properties (p r : ℕ) [Fact p.Prime] (hr : 0<r) :
    Algebra.adjoin (ZMod p) ({ξ p r}:Set (E p r))=⊤ ∧
      IsUnit (ξ p r) ∧ (ξ p r)^r=1 ∧ orderOf (ξ p r)=r := by sorry
end ANTLocal.Ch21

namespace AKSSetup
/-- The original chapter's quotient presentation of ξ, retained for its
read-only downstream remarks. This is the actual class of X. -/
noncomputable def xi (S : AKSSetup) :
    Polynomial (ZMod S.p) ⧸ Ideal.span ({Polynomial.X^S.r-1} : Set (Polynomial (ZMod S.p))) :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X^S.r-1} : Set (Polynomial (ZMod S.p))))
    Polynomial.X
end AKSSetup
