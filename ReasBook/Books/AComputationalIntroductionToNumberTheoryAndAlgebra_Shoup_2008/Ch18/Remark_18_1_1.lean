/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_1

/-!
# Remark 18.1.1 (Shoup, §18.1): the sequence setup

Throughout §18.1, `F` is a field, `V` is an `F`-vector space, and `Ψ = {αᵢ}_{i=0}^{∞}` is an
infinite sequence with `αᵢ ∈ V` for every `i = 0, 1, 2, …`. In Lean this is simply a function
`Ψ : ℕ → V` over a fixed field and module structure; the membership `αᵢ ∈ V` is the codomain
of `Ψ`. This remark records that setup, so it introduces no new notion: the sequence is
consumed by the existing owner `LinearlyGenerated.IsLinearlyGenerated F Ψ` from
Definition 18.1.1, which takes the field `F` explicitly and the sequence as its argument.
-/

open LinearlyGenerated

section

universe u v

variable (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V] (Ψ : ℕ → V)

/-
Remark 18.1.1 — the ambient data of §18.1 is a field `F`, an `F`-vector space `V`, and an
infinite sequence `Ψ : ℕ → V` with `αᵢ = Ψ i ∈ V` for every `i = 0, 1, 2, …`. This setup is
the interface exposed by the canonical owner `LinearlyGenerated.IsLinearlyGenerated`, which
takes the field `F` explicitly and the sequence `Ψ` as its argument; the remark asserts
nothing further.
-/

#check (LinearlyGenerated.IsLinearlyGenerated :
  (F : Type) → [Field F] → {V : Type} → [AddCommGroup V] → [Module F V] →
    (ℕ → V) → Prop)

end
