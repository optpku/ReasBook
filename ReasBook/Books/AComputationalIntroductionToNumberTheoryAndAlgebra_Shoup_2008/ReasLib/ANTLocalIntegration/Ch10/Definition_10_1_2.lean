/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_7_Fermat

/-!
# Definition 10.1.2 (source §10.2): the first-attempt test set `Lₙ`

Source (Shoup §10.2): *"We now make a first attempt at defining a suitable set `Lₙ`. Let us define
`Lₙ := { α ∈ Zₙ⁺ : α ^ (n - 1) = 1 }`."*

The carrier is `Set (ZMod n)`, shared with `millerRabinNonzero`, `fermatSet`, and `millerRabinSet`.
The source's `Zₙ⁺` is the project owner `Ch10.millerRabinNonzero n = { a | a ≠ 0 }`, so `Lₙ` is
exactly the existing owner `Ch10.fermatSet n = { a | a ≠ 0 ∧ a ^ (n - 1) = 1 }` of
`Ch10/Remark_10_1_7_Fermat.lean`; no second owner is introduced. The label is carried by the
reuse block below and by the bridge specification `sourceSet_eq_fermatSet`. Statements only;
deferred proof bodies are exactly `:= sorry`.
-/

@[expose] public section

namespace Ch10

/- **Definition 10.1.2.** Canonical reuse of the first-attempt test set `Lₙ` of Shoup §10.2,
`Lₙ = { α ∈ Zₙ⁺ : α ^ (n - 1) = 1 }`. The set itself is the existing owner `fermatSet n`
(`Ch10/Remark_10_1_7_Fermat.lean`); `mem_fermatSet` records the membership criterion
`a ∈ fermatSet n ↔ a ≠ 0 ∧ a ^ (n - 1) = 1`, and `fermatSet_subset_nonzero` records the
restriction to `Zₙ⁺`. -/
#check fermatSet
#check mem_fermatSet
#check fermatSet_subset_nonzero

/-- **Definition 10.1.2.** The first-attempt set `Lₙ` is exactly the canonical owner
`fermatSet n`: the source set-builder restricted to the nonzero residues
`Zₙ⁺ = millerRabinNonzero n` with `α ^ (n - 1) = 1` equals `fermatSet n`. -/
theorem sourceSet_eq_fermatSet (n : ℕ) :
    {a : ZMod n | a ∈ millerRabinNonzero n ∧ a ^ (n - 1) = 1} = fermatSet n :=
  sorry

end Ch10

end
