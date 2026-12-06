/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.LinearlyGenerated

/-!
# Definition 18.1.1 (Shoup, §18.1): linearly generated sequences

Let `F` be a field, `V` an `F`-vector space, and `Ψ : ℕ → V` a sequence in `V` (Shoup writes
`Ψ = {αᵢ}`). The sequence `Ψ` is *linearly generated over `F`* when there is an order `k` and
scalars `c₀, …, c_{k-1} ∈ F` satisfying the recurrence

`α_{k+i} = ∑_{j=0}^{k-1} cⱼ • α_{j+i}`  for all `i = 0, 1, 2, …`,

i.e. `Ψ (k+i) = ∑ j : Fin k, c j • Ψ (j+i)`. The source's second sentence — that `Ψ` is
determined by its initial segment `α₀, …, α_{k-1}` together with the coefficients — is the
companion result `LinearlyGenerated.eq_of_eq_init`.

The reusable owner of the predicate is `LinearlyGenerated.IsLinearlyGenerated` in
`ReasLib/LinearAlgebra/LinearlyGenerated.lean`; this file records the source entry as a check of
the fully qualified owner.
-/

/- Definition 18.1.1 — the reusable owner of linearly generated sequences. -/

#check (LinearlyGenerated.IsLinearlyGenerated :
  (F : Type) → [Field F] → {V : Type} → [AddCommGroup V] → [Module F V] →
    (ℕ → V) → Prop)
