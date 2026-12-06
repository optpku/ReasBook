/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_3_2_Independence
public import Mathlib.Data.Fintype.Card

/-!
# Remark 8.3.2: mutual independence versus `n`-wise independence

For a finite family `{X_i}_{i ∈ I}` of random variables with `n := |I| > 0`, the source records
that mutual independence is equivalent to `n`-wise independence, and that for `0 < k ≤ n` the
family is `k`-wise independent exactly when every subfamily `{X_j}_{j ∈ J}` with `J ⊆ I` and
`|J| = k` is mutually independent.

Mutual independence is mathlib's `ProbabilityTheory.iIndepFun`; the `k`-wise layer is the
reusable predicate `ProbabilityTheory.kWiseIndep` of
`Ch8.Remark_8_3_2_Independence`. The two source clauses are stated below as atomic labeled
theorems.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type*} {ι : Type*} {β : ι → Type*}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)]

/-- Remark 8.3.2 (1): if `n := |I| > 0`, then the finite family `{X_i}_{i ∈ I}` is mutually
independent if and only if it is `n`-wise independent. -/
theorem iIndepFun_iff_of_card_pos (f : ∀ i, Ω → β i) (μ : Measure Ω) [Fintype ι]
    (hn : 0 < Fintype.card ι) :
    iIndepFun f μ ↔ kWiseIndep f (Fintype.card ι) μ := sorry

/-- Remark 8.3.2 (2): if `n := |I| > 0` and `0 < k ≤ n`, then `{X_i}_{i ∈ I}` is `k`-wise
independent if and only if `{X_j}_{j ∈ J}` is mutually independent for every `J ⊆ I` with
`|J| = k`, i.e. for every `Finset` `J` with `J.card = k` the restricted family `J.restrict f`
satisfies `iIndepFun`. Under the present `kWiseIndep` owner this biconditional is the defining
characterization, so it holds without the source side conditions; they are retained here as
ambient hypotheses, which is why the declaration carries a guarded `_of_card_pos` name. -/
theorem kWiseIndep_iff_forall_finset_card_eq_of_card_pos (f : ∀ i, Ω → β i) (μ : Measure Ω)
    [Fintype ι] (hn : 0 < Fintype.card ι) {k : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card ι) :
    kWiseIndep f k μ ↔ ∀ J : Finset ι, J.card = k → iIndepFun (J.restrict f) μ := sorry

end ProbabilityTheory

-- Remark 8.3.2 canonical reuse: mathlib already owns mutual independence (`iIndepFun`), its
-- finite-subfamily characterization (`iIndepFun_iff_finset`), the pairwise projection
-- (`iIndepFun.indepFun`), and the event-level analogue (`iIndepSet`).
#check @ProbabilityTheory.iIndepFun
#check @ProbabilityTheory.iIndepFun_iff_finset
#check @ProbabilityTheory.iIndepFun.indepFun
#check @ProbabilityTheory.iIndepSet
