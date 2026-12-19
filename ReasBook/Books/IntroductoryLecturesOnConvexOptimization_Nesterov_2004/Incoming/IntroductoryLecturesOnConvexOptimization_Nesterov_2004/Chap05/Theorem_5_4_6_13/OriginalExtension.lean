/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_4_6_13.OriginalGraph

/-! # Feasible extensions of the graph-admissible barrier -/

noncomputable section

namespace ConeComposition.Original

open Set Topology

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

variable {Q : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
  {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂}
  {β μ ν : NNReal}

/-- Restriction of the formula as a function. Arbitrary ambient data need not
give a continuous map. Continuity is required of each extension separately. -/
def coneCompositionBarrierOnFeasibleInterior
    (Q : Set E₁) (Q₂ : Set (E₂ × E₃)) (K : ConvexCone ℝ E₂)
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂)
    (β : NNReal) :
    interior (coneCompositionFeasibleSet Q K ξ Q₂) → ℝ :=
  fun q => coneCompositionBarrier F Φ ξ β q.1

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedSpace ℝ E₃] in
@[simp] theorem coneCompositionBarrierOnFeasibleInterior_apply
    (q : interior (coneCompositionFeasibleSet Q K ξ Q₂)) :
    coneCompositionBarrierOnFeasibleInterior Q Q₂ K F Φ ξ β q =
      coneCompositionBarrier F Φ ξ β q := rfl

/-- When the ambient formula is continuous it has the bundled type from
the original file, with exactly the same values. -/
def bundleOnFeasibleInterior
    (hc : ContinuousOn (coneCompositionBarrier F Φ ξ β)
      (interior (coneCompositionFeasibleSet Q K ξ Q₂))) :
    C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ) :=
  ⟨coneCompositionBarrierOnFeasibleInterior Q Q₂ K F Φ ξ β, hc.restrict⟩

def coneCompositionGraphAdmissibleInterior
    (Q : Set E₁) (Q₂ : Set (E₂ × E₃)) (K : ConvexCone ℝ E₂)
    (ξ : E₁ → E₂) :
    Set (E₁ × E₃) :=
  interior (coneCompositionFeasibleSet Q K ξ Q₂) ∩
    (fun q : E₁ × E₃ ↦ (ξ q.1, q.2)) ⁻¹' interior Q₂

def coneCompositionGraphAdmissibleInteriorInFeasibleInterior
    (Q : Set E₁) (Q₂ : Set (E₂ × E₃)) (K : ConvexCone ℝ E₂)
    (ξ : E₁ → E₂) :
    Set (interior (coneCompositionFeasibleSet Q K ξ Q₂)) :=
  { q | (ξ q.1.1, q.1.2) ∈ interior Q₂ }

def IsConeCompositionSourceBarrierExtensionOnFeasibleInterior
    [InnerProductSpace ℝ (E₁ × E₃)]
    [CompleteSpace (E₁ × E₃)]
    [InnerProductSpace ℝ (E₂ × E₃)]
    [CompleteSpace (E₂ × E₃)]
    (Q : Set E₁) (Q₂ : Set (E₂ × E₃)) (K : ConvexCone ℝ E₂)
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂)
    (β μ ν : NNReal)
    (Ψ : E₁ × E₃ → ℝ)
    (Ψfeas :
      { ψ : C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ) //
          Set.EqOn ψ
            (coneCompositionBarrierOnFeasibleInterior Q Q₂ K F Φ ξ β)
            (coneCompositionGraphAdmissibleInteriorInFeasibleInterior Q Q₂ K ξ) }) : Prop :=
  Set.EqOn Ψ (coneCompositionBarrier F Φ ξ β)
    (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ) ∧
  IsBarrierFunctionOn
    (coneCompositionFeasibleSet Q K ξ Q₂)
    Ψfeas.1 ∧
  IsSelfConcordantBarrierOnWith
    (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ)
    (μ + β ^ 3 * ν)
    Ψ

class IsConeCompositionBarrierSourceBarrierOnFeasibleInterior
    [InnerProductSpace ℝ (E₁ × E₃)]
    [CompleteSpace (E₁ × E₃)]
    [InnerProductSpace ℝ (E₂ × E₃)]
    [CompleteSpace (E₂ × E₃)]
    (Q : Set E₁) (Q₂ : Set (E₂ × E₃)) (K : ConvexCone ℝ E₂)
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂)
    (β μ ν : NNReal) : Prop where
  exists_barrierFunctionOn :
    ∃ Ψfeas :
      { ψ : C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ) //
          Set.EqOn ψ
            (coneCompositionBarrierOnFeasibleInterior Q Q₂ K F Φ ξ β)
            (coneCompositionGraphAdmissibleInteriorInFeasibleInterior Q Q₂ K ξ) },
      IsBarrierFunctionOn
        (coneCompositionFeasibleSet Q K ξ Q₂)
        Ψfeas.1
  exists_graphAdmissibleSelfConcordantExtension :
    ∃ Ψ : E₁ × E₃ → ℝ,
      Set.EqOn Ψ (coneCompositionBarrier F Φ ξ β)
        (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ) ∧
      IsSelfConcordantBarrierOnWith
        (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ)
        (μ + β ^ 3 * ν)
        Ψ

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedSpace ℝ E₃] in
theorem isConeCompositionBarrierSourceBarrierOnFeasibleInterior_iff
    [InnerProductSpace ℝ (E₁ × E₃)]
    [CompleteSpace (E₁ × E₃)]
    [InnerProductSpace ℝ (E₂ × E₃)]
    [CompleteSpace (E₂ × E₃)]
    (Q : Set E₁) (Q₂ : Set (E₂ × E₃)) (K : ConvexCone ℝ E₂)
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂)
    (β μ ν : NNReal) :
    IsConeCompositionBarrierSourceBarrierOnFeasibleInterior
        Q Q₂ K F Φ ξ β μ ν ↔
      (∃ Ψfeas :
        { ψ : C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ) //
            Set.EqOn ψ
              (coneCompositionBarrierOnFeasibleInterior Q Q₂ K F Φ ξ β)
              (coneCompositionGraphAdmissibleInteriorInFeasibleInterior Q Q₂ K ξ) },
          IsBarrierFunctionOn
            (coneCompositionFeasibleSet Q K ξ Q₂)
            Ψfeas.1) ∧
        ∃ Ψ : E₁ × E₃ → ℝ,
          Set.EqOn Ψ (coneCompositionBarrier F Φ ξ β)
            (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ) ∧
          IsSelfConcordantBarrierOnWith
            (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ)
            (μ + β ^ 3 * ν)
            Ψ :=
  ⟨fun h => ⟨h.exists_barrierFunctionOn, h.exists_graphAdmissibleSelfConcordantExtension⟩,
    fun h => ⟨h.1, h.2⟩⟩

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedSpace ℝ E₃] in
theorem
    IsConeCompositionBarrierSourceBarrierOnFeasibleInterior.graphAdmissibleSelfConcordantExtension
    [InnerProductSpace ℝ (E₁ × E₃)]
    [CompleteSpace (E₁ × E₃)]
    [InnerProductSpace ℝ (E₂ × E₃)]
    [CompleteSpace (E₂ × E₃)]
    {Q : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
    {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂}
    {β μ ν : NNReal}
    (h :
      IsConeCompositionBarrierSourceBarrierOnFeasibleInterior
        Q Q₂ K F Φ ξ β μ ν) :
    ∃ Ψ : E₁ × E₃ → ℝ,
      Set.EqOn Ψ (coneCompositionBarrier F Φ ξ β)
        (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ) ∧
      IsSelfConcordantBarrierOnWith
        (coneCompositionGraphAdmissibleInterior Q Q₂ K ξ)
        (μ + β ^ 3 * ν)
        Ψ :=
  h.exists_graphAdmissibleSelfConcordantExtension

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedSpace ℝ E₃] in
theorem IsConeCompositionBarrierSourceBarrierOnFeasibleInterior.barrierFunctionOn
    [InnerProductSpace ℝ (E₁ × E₃)]
    [CompleteSpace (E₁ × E₃)]
    [InnerProductSpace ℝ (E₂ × E₃)]
    [CompleteSpace (E₂ × E₃)]
    {Q : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
    {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂}
    {β μ ν : NNReal}
    (h :
      IsConeCompositionBarrierSourceBarrierOnFeasibleInterior
        Q Q₂ K F Φ ξ β μ ν) :
    ∃ Ψfeas :
      { ψ : C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ) //
          Set.EqOn ψ
            (coneCompositionBarrierOnFeasibleInterior Q Q₂ K F Φ ξ β)
            (coneCompositionGraphAdmissibleInteriorInFeasibleInterior Q Q₂ K ξ) },
      IsBarrierFunctionOn
        (coneCompositionFeasibleSet Q K ξ Q₂)
        Ψfeas.1 :=
  h.exists_barrierFunctionOn

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedSpace ℝ E₃] in
theorem IsConeCompositionBarrierSourceBarrierOnFeasibleInterior.exists_barrierFunctionWitness
    [InnerProductSpace ℝ (E₁ × E₃)]
    [CompleteSpace (E₁ × E₃)]
    [InnerProductSpace ℝ (E₂ × E₃)]
    [CompleteSpace (E₂ × E₃)]
    {Q : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
    {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂}
    {β μ ν : NNReal}
    (h :
      IsConeCompositionBarrierSourceBarrierOnFeasibleInterior
        Q Q₂ K F Φ ξ β μ ν) :
    ∃ Ψfeas : C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ),
      IsBarrierFunctionOn
        (coneCompositionFeasibleSet Q K ξ Q₂)
        Ψfeas :=
  by
    obtain ⟨ψ, hψ⟩ := h.exists_barrierFunctionOn
    exact ⟨ψ.1, hψ⟩

omit [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedSpace ℝ E₃] in
theorem IsConeCompositionSourceBarrierExtensionOnFeasibleInterior.toSourceBarrierOnFeasibleInterior
    [InnerProductSpace ℝ (E₁ × E₃)]
    [CompleteSpace (E₁ × E₃)]
    [InnerProductSpace ℝ (E₂ × E₃)]
    [CompleteSpace (E₂ × E₃)]
    {Q : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
    {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂}
    {β μ ν : NNReal}
    {Ψ : E₁ × E₃ → ℝ}
    {Ψfeas :
      { ψ : C(interior (coneCompositionFeasibleSet Q K ξ Q₂), ℝ) //
          Set.EqOn ψ
            (coneCompositionBarrierOnFeasibleInterior Q Q₂ K F Φ ξ β)
            (coneCompositionGraphAdmissibleInteriorInFeasibleInterior Q Q₂ K ξ) }}
    (hext :
      IsConeCompositionSourceBarrierExtensionOnFeasibleInterior
        Q Q₂ K F Φ ξ β μ ν Ψ Ψfeas) :
    IsConeCompositionBarrierSourceBarrierOnFeasibleInterior
      Q Q₂ K F Φ ξ β μ ν :=
  ⟨⟨Ψfeas, hext.2.1⟩, ⟨Ψ, hext.1, hext.2.2⟩⟩

end ConeComposition.Original
