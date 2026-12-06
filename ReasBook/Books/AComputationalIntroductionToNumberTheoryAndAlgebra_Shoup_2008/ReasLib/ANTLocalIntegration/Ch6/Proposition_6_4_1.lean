/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Equiv.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Proposition_6_4_1_Relabeling

/-!
# Proposition 6.4.1: a group isomorphism is a "renaming" of the group elements

Shoup, Proposition 6.4.1 (prose stress remark): a group isomorphism `ρ : G → G'` is essentially
just a "renaming" of the group elements. Written out, rename each label and entry of the addition
table of `G`: row `a ↦ ρ a`, column `b ↦ ρ b`, entry `a + b ↦ ρ (a + b)`. Because `ρ` is bijective,
every element of `G'` appears exactly once as a row label and once as a column label; and
because `ρ (a + b) = ρ a + ρ b`, the result is an addition table for `G'`.

Translation. The displayed relabeling equation `ρ (a + b) = ρ a + ρ b` is the additive law
`AddEquiv.map_add`, and "every element of `G'` appears exactly once" is stated elementwise as
`ρ (ρ.symm y) = y` for row labels and `ρ.symm (ρ x) = x` for column labels. The converse
construction, that a bijection consistent with addition is a bundled additive equivalence, is
`Ch6.relabelingAddEquiv`.
-/

public section

universe u v

namespace Ch6

/-- Proposition 6.4.1 (1): the entry law of the relabeled addition table. For a renaming
`ρ : G ≃+ G'` of abelian groups, the entry in row `a` and column `b` gets renamed consistently,
i.e. `ρ (a + b) = ρ a + ρ b`. This is the source's displayed equation and is mathlib's additive
law `AddEquiv.map_add`. -/
theorem proposition_6_4_1_relabeling_law {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (ρ : G ≃+ G') (a b : G) : ρ (a + b) = ρ a + ρ b :=
  sorry

/-- Proposition 6.4.1 (2): every element of `G'` appears exactly once as a row label, stated
elementwise: the row named `y` in the renamed table is the row whose original label was
`ρ.symm y`, so `ρ (ρ.symm y) = y`. -/
theorem proposition_6_4_1_row_labels_exactly_once {G : Type u} {G' : Type v} [AddCommGroup G]
    [AddCommGroup G'] (ρ : G ≃+ G') (y : G') : ρ (ρ.symm y) = y :=
  sorry

/-- Proposition 6.4.1 (3): every element of `G` appears exactly once as a column label, stated
elementwise: relabeling the column named `x` by `ρ` gives the column named `ρ x` in `G'`, so
`ρ.symm (ρ x) = x`. -/
theorem proposition_6_4_1_column_labels_exactly_once {G : Type u} {G' : Type v}
    [AddCommGroup G] [AddCommGroup G'] (ρ : G ≃+ G') (x : G) : ρ.symm (ρ x) = x :=
  sorry

/-- Proposition 6.4.1 (4): the renaming is itself an additive isomorphism. For a bijection
`e : G ≃ G'` of abelian groups that consistently renames addition, i.e. `e (a + b) = e a + e b`,
the relabeled table is an addition table for `G'`: there is a bundled additive equivalence
`G ≃+ G'` (the witness is `Ch6.relabelingAddEquiv e he`). -/
theorem proposition_6_4_1_relabeled_table_is_add_group {G : Type u} {G' : Type v}
    [AddCommGroup G] [AddCommGroup G'] (e : G ≃ G') (he : ∀ a b : G, e (a + b) = e a + e b) :
    Nonempty (G ≃+ G') :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Proposition 6.4.1: the displayed additive law on a group
-- isomorphism, its bijectivity via elementwise inverse laws, and the relabeling constructor.
#check @AddEquiv.map_add
#check @AddEquiv.symm_apply_apply
#check @AddEquiv.apply_symm_apply
#check @Ch6.relabelingAddEquiv
#check @Ch6.relabelingAddEquiv_apply
#check @Ch6.proposition_6_4_1_relabeling_law
#check @Ch6.proposition_6_4_1_row_labels_exactly_once
#check @Ch6.proposition_6_4_1_column_labels_exactly_once
#check @Ch6.proposition_6_4_1_relabeled_table_is_add_group
