/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Notation 6.2.4: parentheses-free sums and intersections of subgroups

For subgroups of an abelian additive group, the sum is commutative and associative, so a finite
sum `H₁ + ⋯ + H_k` can be written without parentheses and is independent of the order of the
summands; the same holds for intersections.

Mathlib realizes the binary sum and intersection as the lattice join `⊔` and meet `⊓` on
`AddSubgroup G`. The finite operations are `Finset.sup` and `Finset.inf`; this file gives the
source-facing binary laws and thin subgroup-specific wrappers for the finite operations.
-/

public section

universe u v

namespace Ch6

/-- Notation 6.2.4 (1): the sum of two subgroups of an abelian group is commutative,
`H₁ + H₂ = H₂ + H₁`, where the sum is the lattice join `⊔` in `AddSubgroup G`. -/
theorem addSum_comm {G : Type u} [AddCommGroup G] (H₁ H₂ : AddSubgroup G) :
    H₁ ⊔ H₂ = H₂ ⊔ H₁ :=
  sorry

/-- Notation 6.2.4 (2): the sum of subgroups of an abelian group is associative,
`(H₁ + H₂) + H₃ = H₁ + (H₂ + H₃)`. -/
theorem addSum_assoc {G : Type u} [AddCommGroup G] (H₁ H₂ H₃ : AddSubgroup G) :
    (H₁ ⊔ H₂) ⊔ H₃ = H₁ ⊔ (H₂ ⊔ H₃) :=
  sorry

/-- Notation 6.2.4 (3): the intersection of two subgroups of an abelian group is commutative,
`H₁ ∩ H₂ = H₂ ∩ H₁`, where the intersection is the lattice meet `⊓` in `AddSubgroup G`. -/
theorem addInter_comm {G : Type u} [AddCommGroup G] (H₁ H₂ : AddSubgroup G) :
    H₁ ⊓ H₂ = H₂ ⊓ H₁ :=
  sorry

/-- Notation 6.2.4 (4): the intersection of subgroups of an abelian group is associative,
`(H₁ ∩ H₂) ∩ H₃ = H₁ ∩ (H₂ ∩ H₃)`. -/
theorem addInter_assoc {G : Type u} [AddCommGroup G] (H₁ H₂ H₃ : AddSubgroup G) :
    (H₁ ⊓ H₂) ⊓ H₃ = H₁ ⊓ (H₂ ⊓ H₃) :=
  sorry

/-- Notation 6.2.4 (5): the parentheses-free finite sum `H₁ + ⋯ + H_k` of subgroups, indexed by a
finite set `s`, is the finite supremum `s.sup H` in `AddSubgroup G`. -/
def finiteAddSum {G : Type u} [AddCommGroup G] {ι : Type v} (s : Finset ι)
    (H : ι → AddSubgroup G) : AddSubgroup G :=
  s.sup H

/-- Membership in the finite sum `finiteAddSum s H` is membership in the finite supremum
`s.sup H`. -/
theorem finiteAddSum_mem_iff {G : Type u} [AddCommGroup G] {ι : Type v} (s : Finset ι)
    (H : ι → AddSubgroup G) (x : G) :
    x ∈ finiteAddSum s H ↔ x ∈ s.sup H :=
  sorry

/-- Notation 6.2.4 (6): the finite sum of subgroups does not depend on the order of the
summands: reindexing a finite family through an embedding leaves the sum unchanged. -/
theorem finiteAddSum_reindex {G : Type u} [AddCommGroup G] {ι κ : Type v} (s : Finset ι)
    (H : κ → AddSubgroup G) (e : ι ↪ κ) :
    finiteAddSum (s.map e) H = finiteAddSum s (H ∘ e) :=
  sorry

/-- Notation 6.2.4 (7): the parentheses-free finite intersection `H₁ ∩ ⋯ ∩ H_k` of subgroups,
indexed by a finite set `s`, is the finite infimum `s.inf H` in `AddSubgroup G`. -/
def finiteInter {G : Type u} [AddCommGroup G] {ι : Type v} (s : Finset ι)
    (H : ι → AddSubgroup G) : AddSubgroup G :=
  s.inf H

/-- Membership in the finite intersection `finiteInter s H` is membership in the finite infimum
`s.inf H`. -/
theorem finiteInter_mem_iff {G : Type u} [AddCommGroup G] {ι : Type v} (s : Finset ι)
    (H : ι → AddSubgroup G) (x : G) :
    x ∈ finiteInter s H ↔ x ∈ s.inf H :=
  sorry

/-- Notation 6.2.4 (8): the finite intersection of subgroups does not depend on the order of the
subgroups: reindexing a finite family through an embedding leaves the intersection unchanged. -/
theorem finiteInter_reindex {G : Type u} [AddCommGroup G] {ι κ : Type v} (s : Finset ι)
    (H : κ → AddSubgroup G) (e : ι ↪ κ) :
    finiteInter (s.map e) H =
      finiteInter s (fun i ↦ H (e i)) :=
  sorry

/- Canonical lattice anchors used by the binary laws above. -/
#check (sup_comm : ∀ {α : Type u} [SemilatticeSup α] (a b : α), a ⊔ b = b ⊔ a)
#check (sup_assoc : ∀ {α : Type u} [SemilatticeSup α] (a b c : α),
  a ⊔ b ⊔ c = a ⊔ (b ⊔ c))
#check (inf_comm : ∀ {α : Type u} [SemilatticeInf α] (a b : α), a ⊓ b = b ⊓ a)
#check (inf_assoc : ∀ {α : Type u} [SemilatticeInf α] (a b c : α),
  a ⊓ b ⊓ c = a ⊓ (b ⊓ c))

/- Canonical finite-supremum and binary-sum membership anchors. -/
#check (fun {β γ α : Type u} [SemilatticeSup α] [OrderBot α] (s : Finset β) (t : Finset γ)
  (f : β → γ → α) ↦ Finset.sup_comm s t f)
#check ((@AddSubgroup.mem_sup : ∀ {G : Type u} [AddCommGroup G] {H₁ H₂ : AddSubgroup G} {x : G},
  x ∈ H₁ ⊔ H₂ ↔ ∃ y ∈ H₁, ∃ z ∈ H₂, y + z = x))

end Ch6

end
