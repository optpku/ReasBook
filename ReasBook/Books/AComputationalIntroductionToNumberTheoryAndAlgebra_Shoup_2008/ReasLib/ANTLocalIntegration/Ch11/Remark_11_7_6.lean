/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
@[expose] public section
noncomputable section
open scoped ENNReal
namespace AntStatements.Ch11

/-- Actual occupied RAM cells, so the source space bound cannot be supplied as an unrelated scalar. -/
def sourceMemoryCellsAtMost (program : ANTLocal.RandomIntRAM.Program)
    (input : List ℤ) (cells : ℕ) : Prop :=
  ∀ fuel state,
    state ∈ (ANTLocal.RandomIntRAM.run program ANTLocal.RandomIntRAM.noOracles input fuel).support →
    ∀ i : ℕ, cells ≤ i → state.core.memory i = 0

/-- Precise transcription of the source's explicitly heuristic Pollard restricted-interval claim.
This is a proposition naming the heuristic, not an unconditional theorem or an axiom.
O(log w) field-element storage is expressed as O(len(p)log(w)) binary storage cells. -/
def pollard_interval_heuristic : Prop :=
  ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
    ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ), orderOf γ = q →
    ∀ lo w : ℕ, 0 < w → lo + w ≤ q →
    ∀ x : ℕ, lo ≤ x → x < lo + w → γ ^ x = α →
    let input := [(p : ℤ),(q : ℤ),((γ : ZMod p).val : ℤ),((α : ZMod p).val : ℤ),(lo : ℤ),(w : ℤ)]
    ANTLocal.RandomIntRAM.ExpectedWithin program input (fun out => out = [(x : ℤ)])
      (ENNReal.ofReal (K * Real.sqrt w * (p.size + 1)^e)) C d ∧
    sourceMemoryCellsAtMost program input (K * (p.size + 1) * (w.size + 1))

/-!
Source Notes: the algorithm in §11.2.5 is a variant of an algorithm of Pollard[76]; Pollard's
version is more efficient but depends on stronger heuristics. The restricted-interval method
has heuristic square-root-width time and logarithmic-many field elements of storage, and is
useful for reducing the space requirement in printed Exercise11.13. The proposition above
records that heuristic source claim without asserting its truth.
-/
end AntStatements.Ch11

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 358.

-/
