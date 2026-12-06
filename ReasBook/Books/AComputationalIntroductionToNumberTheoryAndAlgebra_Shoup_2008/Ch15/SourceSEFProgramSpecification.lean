/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFAlgebra
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace AntStatements.Ch15

abbrev SourceSEFTrace (n y N : ℕ) [NeZero n] :=
  SourceSEFPositiveShift (sourceSEFSmoothUnits n y) × (Fin N → (ZMod n)ˣ) × (Fin N → ℕ)

/-- Record the accepted delta, roots and actual attempt counts; this does not provide the factorization of n. -/
def sourceSEFTraceEncoding {n y N : ℕ} [NeZero n] (o : SourceSEFTrace n y N) : List ℤ :=
  (((o.1.val : (ZMod n)ˣ) : ZMod n).val : ℤ) ::
    ((List.ofFn (fun i => ((o.2.1 i : ZMod n).val : ℤ))) ++
      List.ofFn (fun i => (o.2.2 i + 1 : ℤ)))

/-- A real full SEF implementation has the entire source output distribution and cannot use a factoring oracle. -/
def SourceSEFMachineLaw (program : ANTLocal.RandomIntRAM.Program)
    (n y : ℕ) [NeZero n] (hvalid : SourceSEFValid n y) : Prop :=
  ANTLocal.RandomIntRAM.NoOracle program ∧
    ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
      [(n : ℤ),(y : ℤ)] (sourceSEFValidOutput n) = 1 ∧
    ∀ z : ℤ, ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
      [(n : ℤ),(y : ℤ)] (fun out => out = [z]) = sourceSEFOutputLaw n y hvalid z

end AntStatements.Ch15
