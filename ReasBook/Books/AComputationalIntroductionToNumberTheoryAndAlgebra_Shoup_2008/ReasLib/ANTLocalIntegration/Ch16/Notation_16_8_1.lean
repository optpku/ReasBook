/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_8_2
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16
noncomputable abbrev inverseMod {F : Type*} [Field F] (g f : F[X]) : F[X] :=
  rationalMod 1 g f
theorem inverseMod_unique {F : Type*} [Field F] (g f : F[X])
    (hf : f ≠ 0) (hcop : IsCoprime g f) :
    ∃! z : F[X], f ∣ g * z - 1 ∧ z.degree < f.degree := by
  sorry

/-- The displayed inverse notation denotes the unique reduced representative. -/
theorem inverseMod_spec {F : Type*} [Field F] (g f : F[X])
    (hf : f ≠ 0) (hcop : IsCoprime g f) :
    f ∣ g * inverseMod g f - 1 ∧ (inverseMod g f).degree < f.degree ∧
      ∀ z : F[X], f ∣ g * z - 1 → z.degree < f.degree → z = inverseMod g f := sorry

end ANTLocal.Ch16
