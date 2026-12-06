/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_8_Splitting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_11
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_2
public import Mathlib.RingTheory.AdjoinRoot

/-! PDF page 553 supplies equation (20.5) and the componentwise evaluation
following the truncated JSON item. -/
@[expose] public section
open scoped Classical
open Polynomial ANTLocal.Ch20

namespace EdFComplexity

/-- The existing polynomial formula is definitionally unchanged. -/
theorem oddCharacteristic_splittingPolynomial_eq (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    splittingPoly F (Fintype.card F) k = X ^ ((Fintype.card F ^ k - 1) / 2) - 1 := rfl

theorem oddCharacteristic_card_odd (F : Type*) [Field F] [Fintype F]
    (hchar : 2 < ringChar F) : Odd (Fintype.card F) := by sorry

/-- CRT sends an actual residue class to its reductions modulo the factors.
Evaluation of M_k in those quotients gives the source's componentwise identity. -/
theorem oddCharacteristic_theta_splittingPoly {F : Type*} [Field F] [Fintype F]
    (hchar : 2 < ringChar F) {r : ℕ} (k : ℕ) (hk : 0 < k)
    (g : Fin r → F[X]) (hg : ∀ i, (g i).Monic ∧ Irreducible (g i) ∧ (g i).natDegree = k)
    (hDistinct : Function.Injective g) :
    ∃ theta : AdjoinRoot (∏ j, g j) ≃ₐ[F] ((i : Fin r) → AdjoinRoot (g i)),
      (∀ a : F[X], ∀ i, theta (AdjoinRoot.mk (∏ j, g j) a) i = AdjoinRoot.mk (g i) a) ∧
      ∀ a : AdjoinRoot (∏ j, g j), ∀ i,
        theta (aeval a (oddSplitter (F := F) k)) i =
          aeval (theta a i) (oddSplitter (F := F) k) := by sorry

/-- The same EDF refinement with the odd-characteristic polynomial M_k. -/
noncomputable def oddEdfIteration {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) (H : Finset F[X]) (samples : F[X] → F[X]) : Finset F[X] :=
  H.biUnion fun h ↦
    let d := monicGCD (((oddSplitter (F := F) k).comp (samples h)) %ₘ h) h
    if d = 1 ∨ d = h then {h} else {d, h / d}

end EdFComplexity
