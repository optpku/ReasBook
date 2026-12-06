/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_3_1
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Extension
/-! Evaluation at a primitive r-th root in a degree-s finite field gives
the well-defined Z/pZ-algebra homomorphism τ from E. -/
@[expose] public section
namespace ANTLocal.Ch21
universe u
noncomputable def τ (p r : ℕ) (F : Type u) [Field F] [Algebra (ZMod p) F]
    (ζ : F) (hζ : ζ^r=1) : E p r →ₐ[ZMod p] F :=
  AdjoinRoot.liftAlgHom (modulus p r) (Algebra.ofId (ZMod p) F) ζ (by sorry)
theorem tau_eval (p r : ℕ) (F : Type u) [Field F] [Algebra (ZMod p) F]
    (ζ : F) (hζ : ζ^r=1) (g : Polynomial (ZMod p)) :
    τ p r F ζ hζ (AdjoinRoot.mk (modulus p r) g)=Polynomial.aeval ζ g := by sorry
theorem exists_primitive_root_in_extension (p r s : ℕ) [Fact p.Prime]
    (hr : 0<r) (hs : 0<s) (hdiv : r∣p^s-1)
    (F : Type u) [Field F] [Finite F] [Algebra (ZMod p) F]
    (hcard : Nat.card F=p^s) :
    ∃ ζ : F, IsPrimitiveRoot ζ r ∧
      ∃ hζ : ζ^r=1, τ p r F ζ hζ (ξ p r)=ζ := by sorry
end ANTLocal.Ch21
