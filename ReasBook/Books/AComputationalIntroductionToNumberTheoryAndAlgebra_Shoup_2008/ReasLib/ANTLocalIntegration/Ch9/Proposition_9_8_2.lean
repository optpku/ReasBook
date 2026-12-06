/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_8_2

@[expose] public section
namespace AntStatements.Ch9

theorem proposition_9_8_2_count_iff_output {m : ℕ} (ns : SourceRSPath m)
    (e : RSCountIndex m → ℕ) :
    ns.val = sourceRSBlockSequence m e ↔ sourceRSCountVector ns = e := by
  constructor
  · intro h
    funext j
    change ns.val.count j.val = e j
    rw [h, sourceRSBlockSequence_count]
  · intro h
    rw [← h, sourceRS_counts_determine_sequence]

end AntStatements.Ch9
