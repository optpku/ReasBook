/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_8_5

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProbabilityTheory.PMF.StatisticalDistance

variable {n : ℕ} {S : Fin n → Type*} [∀ j, Fintype (S j)]

/-- The (i)-th hybrid uses the first (i) target marginals and the remaining
initial marginals, with the coordinates sampled independently. -/
def Hybrid {Ω : Type*} (P : PMF Ω) (X Y : ∀ j : Fin n, Ω → S j) (i : Fin (n + 1)) :
    PMF (∀ j, S j) :=
  let p := fun j : Fin n => P.map (if j.val < i.val then Y j else X j)
  productLaw p (tupleLaw_productLaw_normalization p)

theorem hybrid_zero {Ω : Type*} [MeasurableSpace Ω]
    [∀ j, MeasurableSpace (S j)] [∀ j, MeasurableSingletonClass (S j)]
    (P : PMF Ω) (X Y : ∀ j : Fin n, Ω → S j) (hX : iIndepFun X P.toMeasure) :
    Hybrid P X Y 0 = tupleLaw P X := by sorry

theorem hybrid_succ {Ω : Type*} (P : PMF Ω) (X Y : ∀ j : Fin n, Ω → S j) (i : Fin n) :
    (Hybrid P X Y i.castSucc).statisticalDistance (Hybrid P X Y i.succ) =
      (P.map (X i)).statisticalDistance (P.map (Y i)) := by sorry

theorem hybrid_last {Ω : Type*} [MeasurableSpace Ω]
    [∀ j, MeasurableSpace (S j)] [∀ j, MeasurableSingletonClass (S j)]
    (P : PMF Ω) (X Y : ∀ j : Fin n, Ω → S j) (hY : iIndepFun Y P.toMeasure) :
    Hybrid P X Y (Fin.last n) = tupleLaw P Y := by sorry

theorem hybrid_argument_le {Ω : Type*} (P : PMF Ω) (X Y : ∀ j : Fin n, Ω → S j) :
    (Hybrid P X Y 0).statisticalDistance (Hybrid P X Y (Fin.last n)) ≤
      ∑ i : Fin n, (Hybrid P X Y i.castSucc).statisticalDistance (Hybrid P X Y i.succ) := by sorry

theorem hybrid_argument_le_of_step_bounds {Ω : Type*} (P : PMF Ω)
    (X Y : ∀ j : Fin n, Ω → S j) (ε : Fin n → ℝ)
    (hstep : ∀ i : Fin n,
      (Hybrid P X Y i.castSucc).statisticalDistance (Hybrid P X Y i.succ) ≤ ε i) :
    (Hybrid P X Y 0).statisticalDistance (Hybrid P X Y (Fin.last n)) ≤ ∑ i, ε i := by sorry

end ProbabilityTheory.PMF.StatisticalDistance
