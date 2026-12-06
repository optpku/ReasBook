/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin

/-!
# The Fermat set `Lₙ` (source §10.2, Remark 10.1.7)

This module owns the reusable primitive `Ch10.fermatSet n`, the source's set

`Lₙ = { α ∈ Zₙ⁺ : α^(n-1) = 1 }`

of "Fermat liars" modulo `n`, the residues that survive the Fermat test `α^(n-1) = 1` inside
`Zₙ⁺ = millerRabinNonzero n`. The Miller–Rabin set `L′ₙ = millerRabinSet n` is a subset of `Lₙ`
by construction, and the later Carmichael-number items (Theorems 10.1–10.3) consume `Lₙ` too, so
the set is kept here as a standalone owner rather than being folded into the remark.

The carrier `Set (ZMod n)` and the set-builder shape match the sibling owner `Ch10.millerRabinSet`,
so inclusions such as `millerRabinSet n ⊆ fermatSet n` are plain `Set` inclusions requiring no
coercions. Downstream users rely on the membership specification `mem_fermatSet` rather than
unfolding the set-builder; only the `Prop`-valued specifications are deferred.
-/

public section

namespace Ch10

/-- The source's Fermat set `Lₙ` (Shoup §10.2): the residues `α ∈ Zₙ⁺` with `α^(n-1) = 1`, i.e.
`{ α : α ≠ 0 ∧ α^(n-1) = 1 }`. It is the set the Miller–Rabin test replaces by
`millerRabinSet n` (the source's `L′ₙ`). -/
def fermatSet (n : ℕ) : Set (ZMod n) :=
  {a | a ≠ 0 ∧ a ^ (n - 1) = 1}

/-- The defining membership criterion of the Fermat set: a residue `a` lies in `fermatSet n` if
and only if `a ≠ 0` and `a ^ (n - 1) = 1`, the source's description of `Lₙ`. This is the intended
public surface; downstream statements use it rather than unfolding the set-builder. -/
theorem mem_fermatSet (n : ℕ) (a : ZMod n) :
    a ∈ fermatSet n ↔ a ≠ 0 ∧ a ^ (n - 1) = 1 :=
  Iff.rfl

/-- The source's observation `Lₙ ⊆ Zₙ⁺`: every element of the Fermat set `fermatSet n` is a
non-zero residue class, i.e. lies in `millerRabinNonzero n`. -/
theorem fermatSet_subset_nonzero (n : ℕ) :
    fermatSet n ⊆ millerRabinNonzero n :=
  sorry

end Ch10
