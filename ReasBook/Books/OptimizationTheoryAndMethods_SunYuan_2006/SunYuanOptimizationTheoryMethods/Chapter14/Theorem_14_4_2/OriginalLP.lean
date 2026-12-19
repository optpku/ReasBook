/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_4_2

/-! # The double LP condition in the original 14.4.2 draft

The old run simultaneously imposed a maximization below the cuts and a
minimization above them. At the first stage the former makes the initial
objective a lower bound for the recorded value. The latter supplies a
uniform upper bound. This observation resolves both branches of the old
helper without any assumption on directions at infinity.
-/

noncomputable section

open Filter Chapter14
namespace SunYuan.OriginalCuts

variable {n : ℕ}

def cuttingPlaneSubproblemFeasibleSet
    (f : Point n → ℝ) (S : Set (Point n)) (x g : ℕ → Point n) (k : ℕ) :
    Set (ℝ × Point n) :=
  {p |
    p.2 ∈ S ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        p.1 ≤ cuttingPlaneAffineMinorant f (x i) (g i) p.2}

def isCuttingPlaneSubproblemSolution
    (f : Point n → ℝ) (S : Set (Point n)) (x g : ℕ → Point n) (k : ℕ)
    (v : ℝ) (y : Point n) :
    Prop :=
  (v, y) ∈ cuttingPlaneSubproblemFeasibleSet f S x g k ∧
    IsMaxOn Prod.fst
      (cuttingPlaneSubproblemFeasibleSet f S x g k)
      (v, y)

structure CuttingPlaneMethod (n : ℕ) where
  objective : Point n → ℝ
  feasibleSet : Set (Point n)
  objective_convex : ConvexOn ℝ Set.univ objective
  feasibleSet_polyhedral : IsPolyhedralSet feasibleSet
  initialPoint : Point n
  iterate : ℕ → Point n
  subgradient : ℕ → Point n
  lowerValue : ℕ → ℝ
  iterate_one : iterate 1 = initialPoint
  initialPoint_mem : initialPoint ∈ feasibleSet
  subgradient_mem {k : ℕ} (hk : 1 ≤ k) :
    IsSubgradientAt objective (iterate k) (subgradient k)
  linearProgram_step {k : ℕ} (hk : 1 ≤ k) :
    isCuttingPlaneSubproblemSolution
      objective
      feasibleSet
      iterate
      subgradient
      k
      (lowerValue (k + 1))
      (iterate (k + 1))

namespace CuttingPlaneMethod

def sourceLinearProgramFeasibleSet
    (method : CuttingPlaneMethod n) (k : ℕ) :
    Set (ℝ × Chapter14.Point n) :=
  {p |
    p.2 ∈ method.feasibleSet ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        cuttingPlaneAffineMinorant
            method.objective
            (method.iterate i)
            (method.subgradient i)
            p.2 ≤
          p.1}

def solvesSourceLinearProgram
    (method : CuttingPlaneMethod n) (k : ℕ)
    (v : ℝ) (y : Chapter14.Point n) :
    Prop :=
  (v, y) ∈ method.sourceLinearProgramFeasibleSet k ∧
    IsMinOn Prod.fst
      (method.sourceLinearProgramFeasibleSet k)
      (v, y)

def satisfiesSourceLinearProgramStep
    (method : CuttingPlaneMethod n) :
    Prop :=
  ∀ ⦃k : ℕ⦄, 1 ≤ k →
    method.solvesSourceLinearProgram
      k
      (method.lowerValue (k + 1))
      (method.iterate (k + 1))

structure Theorem1442Run (n : ℕ) extends CuttingPlaneMethod n where
  sourceLinearProgram_step : toCuttingPlaneMethod.satisfiesSourceLinearProgramStep

/-- Forget just the reverse maximization field. -/
def epigraph (a : Theorem1442Run n) : EpigraphCuttingPlaneMethod n where
  objective := a.objective
  feasibleSet := a.feasibleSet
  objective_convex := a.objective_convex
  feasibleSet_polyhedral := a.feasibleSet_polyhedral
  initialPoint := a.initialPoint
  iterate := a.iterate
  subgradient := a.subgradient
  lowerValue := a.lowerValue
  iterate_one := a.iterate_one
  initialPoint_mem := a.initialPoint_mem
  subgradient_mem := a.subgradient_mem
  linearProgram_step := fun hk => a.sourceLinearProgram_step hk

lemma initial_le (m : Theorem1442Run n) :
    m.objective m.initialPoint ≤ m.lowerValue 2 := by
  have hm := (m.linearProgram_step (k := 1) le_rfl).2
  rw [isMaxOn_iff] at hm
  apply hm (m.objective m.initialPoint, m.initialPoint)
  refine ⟨m.initialPoint_mem, ?_⟩
  intro i hi hj
  obtain rfl : i = 1 := le_antisymm hj hi
  simp [m.iterate_one, cuttingPlaneAffineMinorant]

lemma frozenBranchWitness_ofStageRayData
    (method : Theorem1442Run n)
    {tailSup : ℝ}
    (htailSup_eq :
      tailSup = sSup ((fun k : ℕ ↦ method.lowerValue (k + 2)) '' Set.Ici 0))
    {ρ : ℕ → ℕ} {d : Chapter14.Point n}
    {m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ}
    {b : Chapter14.Point m}
    (_hpoly : method.feasibleSet = linearlyConstrainedPolyhedron A b)
    (_hNorm :
      Tendsto (fun k : ℕ ↦ ‖method.iterate (ρ k + 1)‖) atTop atTop)
    (_hDir :
      Tendsto
        (fun k : ℕ ↦ ‖method.iterate (ρ k + 1)‖⁻¹ • method.iterate (ρ k + 1))
        atTop
        (nhds d))
    (_hstageRay :
      ∀ k : ℕ, ∀ {t : ℝ}, 0 ≤ t →
        method.iterate (ρ k + 1) + t • d ∈ method.feasibleSet)
    (_hslope_zero :
      ∀ i : ℕ, 1 ≤ i → inner ℝ (method.subgradient i) d = 0)
    (_hpositiveBranchData :
      ∀ {j0 : Fin m}, 0 < (A.transpose.mulVec d) j0 →
        ∃ σ : ℕ → ℕ, ∃ τ : ℕ → ℝ, ∃ jStar : Fin m,
          StrictMono σ ∧
            (∀ k : ℕ, 0 ≤ τ k) ∧
            (∀ k : ℕ, method.iterate (ρ (σ k) + 1) - τ k • d ∈ method.feasibleSet) ∧
            0 < (A.transpose.mulVec d) jStar ∧
            (∀ k : ℕ,
              (A.transpose.mulVec (method.iterate (ρ (σ k) + 1) - τ k • d)) jStar =
                b jStar))
    (_hzeroMul_stageLine :
      (∀ j : Fin m, (A.transpose.mulVec d) j = 0) →
        ∀ k : ℕ, ∀ t : ℝ,
          method.iterate (ρ k + 1) + t • d ∈ method.feasibleSet) :
    (∀ {σ : ℕ → ℕ} {τ : ℕ → ℝ} {jStar : Fin m},
        StrictMono σ →
          (∀ k : ℕ, 0 ≤ τ k) →
          (∀ k : ℕ, method.iterate (ρ (σ k) + 1) - τ k • d ∈ method.feasibleSet) →
          0 < (A.transpose.mulVec d) jStar →
          (∀ k : ℕ,
            (A.transpose.mulVec (method.iterate (ρ (σ k) + 1) - τ k • d)) jStar =
              b jStar) →
          ∃ xBar : Chapter14.Point n,
            xBar ∈ method.feasibleSet ∧ method.objective xBar ≤ tailSup) ∧
      ((∀ j : Fin m, (A.transpose.mulVec d) j = 0) →
        ∃ xBar : Chapter14.Point n,
          xBar ∈ method.feasibleSet ∧ method.objective xBar ≤ tailSup) := by
  have hu : method.objective method.initialPoint ≤ tailSup := by
    rw [htailSup_eq]
    exact (initial_le method).trans
      (le_csSup (epigraph method).lowerValue_tail_bddAbove_optimalValue ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩)
  constructor
  · intros
    exact ⟨_, method.initialPoint_mem, hu⟩
  · intro _
    exact ⟨_, method.initialPoint_mem, hu⟩

end CuttingPlaneMethod
end SunYuan.OriginalCuts
