/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_2_Tuple

/-!
# Ordered blocks of a `Fin n`-indexed random-variable family

For a family `X : (i : Fin n) → Ω → V i` and an index cut `m ≤ n`, the source's 0-based blocks
`{X i}_{i = 1}^{m}` and `{X i}_{i = m+1}^{n}` are realized as the concrete families
`firstBlock X _ : (i : Fin m) → Ω → V i` and
`secondBlock X _ : (j : Fin (n - m)) → Ω → S _`. The glued family `blockFamily X _` places the two
blocks side by side on `Fin m ⊕ Fin (n - m)` so that independence splits indexed by sums can be
applied, with `blockFamily_inl`/`blockFamily_inr` relating it to the ordered blocks.
-/

@[expose] public section

namespace ProbabilityTheory

universe u w uS

/-- The value-type family of the blocks along the cut `m ≤ n`: the left block has the value types
`V (Fin.castLE hmn i)` for `i : Fin m` and the right block the value types
`V (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd m j))` for `j : Fin (n - m)`. -/
def blockValues {m n : Nat} (hmn : m ≤ n) (V : Fin n → Type uS) :
    (i : Fin m ⊕ Fin (n - m)) → Type uS :=
  Sum.elim (fun i ↦ V (Fin.castLE hmn i))
    (fun j ↦ V (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd m j)))

/-- The first block `{X i}_{i = 1}^{m}` of a `Fin n`-indexed family, indexed by `Fin m` with value
types `V (Fin.castLE hmn i)`. -/
def firstBlock {Ω : Type w} {m n : Nat} {V : Fin n → Type uS} (X : (i : Fin n) → Ω → V i)
    (hmn : m ≤ n) : (i : Fin m) → Ω → V (Fin.castLE hmn i) :=
  fun i ↦ X (Fin.castLE hmn i)

/-- Defining property of `firstBlock`. -/
@[simp]
theorem firstBlock_apply {Ω : Type w} {m n : Nat} {V : Fin n → Type uS}
    (X : (i : Fin n) → Ω → V i) (hmn : m ≤ n) (i : Fin m) :
    firstBlock X hmn i = X (Fin.castLE hmn i) := rfl

/-- The second block `{X i}_{i = m+1}^{n}` of a `Fin n`-indexed family, indexed by `Fin (n - m)`
with value types `V (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd m j))`. -/
def secondBlock {Ω : Type w} {m n : Nat} {V : Fin n → Type uS} (X : (i : Fin n) → Ω → V i)
    (hmn : m ≤ n) :
    (j : Fin (n - m)) → Ω → V (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd m j)) :=
  fun j ↦ X (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd m j))

/-- Defining property of `secondBlock`. -/
@[simp]
theorem secondBlock_apply {Ω : Type w} {m n : Nat} {V : Fin n → Type uS}
    (X : (i : Fin n) → Ω → V i) (hmn : m ≤ n) (j : Fin (n - m)) :
    secondBlock X hmn j =
      X (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd m j)) := rfl

/-- The two blocks of a `Fin n`-indexed family placed side by side on `Fin m ⊕ Fin (n - m)`:
`blockFamily X hmn (Sum.inl i) = firstBlock X hmn i` and
`blockFamily X hmn (Sum.inr j) = secondBlock X hmn j`. -/
def blockFamily {Ω : Type w} {m n : Nat} {V : Fin n → Type uS} (X : (i : Fin n) → Ω → V i)
    (hmn : m ≤ n) :
    (i : Fin m ⊕ Fin (n - m)) → Ω → blockValues hmn V i :=
  fun i ω ↦
    match i with
    | Sum.inl i₁ => X (Fin.castLE hmn i₁) ω
    | Sum.inr i₂ => X (Fin.cast (Nat.add_sub_of_le hmn) (Fin.natAdd m i₂)) ω

/-- Defining property of `blockFamily`: it is the first block on the left summand. -/
theorem blockFamily_inl {Ω : Type w} {m n : Nat} {V : Fin n → Type uS}
    (X : (i : Fin n) → Ω → V i) (hmn : m ≤ n) (i : Fin m) :
    HEq (blockFamily X hmn (Sum.inl i)) (firstBlock X hmn i) := sorry

/-- Defining property of `blockFamily`: it is the second block on the right summand. -/
theorem blockFamily_inr {Ω : Type w} {m n : Nat} {V : Fin n → Type uS}
    (X : (i : Fin n) → Ω → V i) (hmn : m ≤ n) (j : Fin (n - m)) :
    HEq (blockFamily X hmn (Sum.inr j)) (secondBlock X hmn j) := sorry

end ProbabilityTheory
