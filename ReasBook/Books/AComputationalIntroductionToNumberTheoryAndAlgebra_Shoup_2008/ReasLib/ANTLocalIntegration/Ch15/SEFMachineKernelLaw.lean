/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSourceParitySolver
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.Lemma_15_3_2

/-! Replacing the powerset support in the mathematical definition of SEF
with the witness returned by the finite 39-instruction parity solver
preserves the entire source probability law, including every factor. -/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace AntStatements.Ch15.SEFParityRows
open MeasureTheory ProbabilityTheory

def relationSupport {n y : ℕ} [NeZero n] (delta : (ZMod n)ˣ)
    (sq : Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) :
    Finset (Fin ((sourceSEFFactorBase y).card+2)) :=
  selectedSupport (show (sourceSEFFactorBase y).card+1 < (sourceSEFFactorBase y).card+2 by omega)
    (fun i => sourceSEFRow n y delta (sq i))

/-- Every actual execution on this source exponent matrix selects exactly
this support. Its integer sums are even, including in the shift column. -/
theorem relationSupport_spec {n y : ℕ} [NeZero n] (delta : (ZMod n)ˣ)
    (sq : Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) :
    (∀ J, MachineSupport (fun i => sourceSEFRow n y delta (sq i)) J ↔ J=relationSupport delta sq) ∧
    (relationSupport delta sq).Nonempty ∧
      ∀ j, Even (∑ i ∈ relationSupport delta sq, sourceSEFRow n y delta (sq i) j) := by
  have spec := selectedSupport_spec (show (sourceSEFFactorBase y).card+1 < (sourceSEFFactorBase y).card+2 by omega)
    (fun i => sourceSEFRow n y delta (sq i))
  exact ⟨fun J => ⟨fun h => machineSupport_unique h spec.1,fun h => h ▸ spec.1⟩,spec.2⟩

def relationGamma {n y : ℕ} [NeZero n] (valid : SourceSEFValid n y) (delta : (ZMod n)ˣ)
    (roots : Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) : (ZMod n)ˣ :=
  let sq := fun i => (roots i)^2
  let J := relationSupport delta sq
  (∏ i ∈ J, roots i)/sourceSEFBeta n y _ valid delta sq J

/-- The actual solver substituted into the source experiment gives the
same distribution on all roots, including multiplicities. -/
theorem relationGamma_law (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y) :
    (sourceSEFRelationsLaw ((sourceSEFFactorBase y).card+2)
      (sourceSEFSmoothUnits n y) (sourceSEFSmoothUnits_nonempty n y hv.1)).map
      (fun o => relationGamma hv o.1.val o.2.1) = sourceSEFRootLaw n y hv := by
  rw [sef_root_law_uniform]
  unfold sourceSEFRelationsLaw
  rw [PMF.map_bind]
  trans (sourceSEFPositiveDeltaLaw (sourceSEFSmoothUnits n y)
    (sourceSEFSmoothUnits_nonempty n y hv.1)).bind (fun _ => PMF.uniformOfFinset (sourceSEFRootSet n)
      (sourceSEFRootSet_nonempty n))
  · congr 1
    funext delta
    rw [PMF.map_bind]
    trans (sourceSEFProductLaw ((sourceSEFFactorBase y).card+2)
      (fun _ => sourceSEFConditionalAlpha (sourceSEFSmoothUnits n y) delta)).map (relationGamma hv delta.val)
    · rw [← PMF.bind_pure_comp]
      congr 1
      funext a
      rw [PMF.map_comp]
      change PMF.map (Function.const _ (relationGamma hv delta.val a)) _ = PMF.pure _
      exact PMF.map_const _ _
    · exact sourceSEF_selected_root_uniform n y hv delta (relationSupport delta.val)
        (fun sq => (relationSupport_spec delta.val sq).2.1) (fun sq => (relationSupport_spec delta.val sq).2.2)
  · exact PMF.bind_const _ _

/-- Equality of the full factor-or-failure distribution required by the
original SEF machine contract. -/
theorem machineKernel_outputLaw (n y : ℕ) [NeZero n] (hv : SourceSEFValid n y) :
    (sourceSEFRelationsLaw ((sourceSEFFactorBase y).card+2)
      (sourceSEFSmoothUnits n y) (sourceSEFSmoothUnits_nonempty n y hv.1)).map
      (fun o => sourceSEFFactorOrFailure n (relationGamma hv o.1.val o.2.1)) = sourceSEFOutputLaw n y hv := by
  rw [sourceSEFOutputLaw, ← relationGamma_law, PMF.map_comp]
  rfl

end AntStatements.Ch15.SEFParityRows
