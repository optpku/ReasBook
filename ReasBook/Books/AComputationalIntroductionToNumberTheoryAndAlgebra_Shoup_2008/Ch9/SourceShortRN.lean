/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling

@[expose] public section
noncomputable section
namespace AntStatements.Ch9

/-- Actual bit-by-bit trial. Prefixes already at least m reject immediately.
An accepted word has consumed all remaining bits. The second component records
the number of fair-bit draws executed by this recursion. -/
def sourceShortRNTrial (m : ℕ) : ℕ → ℕ → PMF (Option ℕ × ℕ)
  | 0, y => PMF.pure (if y < m then some y else none, 0)
  | r + 1, y =>
    if m ≤ y then PMF.pure (none, 0) else
      (PMF.uniformOfFintype Bool).bind (fun b =>
        (sourceShortRNTrial m r (y + if b then 2 ^ r else 0)).map
          (fun o => (o.1, o.2 + 1)))

end AntStatements.Ch9
