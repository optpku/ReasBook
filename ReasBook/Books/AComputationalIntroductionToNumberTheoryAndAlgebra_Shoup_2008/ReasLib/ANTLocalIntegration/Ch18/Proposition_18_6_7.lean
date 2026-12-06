/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
noncomputable def xAction {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V] : Module.End F V where
  toFun v := (Polynomial.X : F[X]) • v
  map_add' := by sorry
  map_smul' := by sorry
theorem polynomial_action_from_x {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V] (p : F[X]) (v : V) :
    p • v = (aeval (xAction (F := F) (V := V)) p) v := by sorry
theorem exponent_and_order {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V] :
    Module.annihilator F[X] V = Ideal.span ({minpoly F (xAction (F := F) (V := V))} : Set F[X]) ∧
      ∀ v : V, Submodule.annihilator (Submodule.span F[X] ({v} : Set V)) =
        Ideal.span ({vectorMinpoly (xAction (F := F) (V := V)) v} : Set F[X]) := by sorry
/-- An element attains the polynomial-module exponent when the annihilator is nonzero. -/
theorem exists_element_order_eq_exponent {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module F[X] V] [IsScalarTower F F[X] V]
    (h : Module.annihilator F[X] V ≠ ⊥) :
    ∃ v : V,
      Submodule.annihilator (Submodule.span F[X] ({v} : Set V)) =
        Module.annihilator F[X] V :=
  sorry

end ANTLocal.Ch18
