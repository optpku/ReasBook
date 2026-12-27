# Statement and notation notes

The numbers below refer to the printed 2023-01 version. Follow a link below to inspect the Lean statement, or use the [result index](RESULTS.md) to look up another item. The first group records mathematical qualifications to the printed text. The second explains conventions and repairs made while formalizing the material.

## Qualifications to the printed statements

### Proposition 1.55

[Lean statement](Ch1/Proposition_1_111.lean) · For odd primes, the exponent in the formula for the discriminant of the maximal real subfield is unchanged. Its sign is positive because the field is totally real. The file proves the value `49` for the seventh roots of unity and checks the disagreement with the printed sign. It treats powers of two separately.

### Proposition 7.54

[Lean statement](Ch7/Remark_7_106.lean) · The count uses both `ramificationIdx = 1` and `inertiaDeg = 1`. The decomposition group orbit has size `e · f`, where `e` is the ramification index and `f` the residue degree. The orbit has a single element precisely when both are one. A residue degree of one alone does not exclude ramification.

### Lemma 19.58

[Lean statement](Ch19/Lemma_19_78.lean) · The kernel-coset family is a basis when the index type is nonempty. For an empty index type the inverse limit is a singleton and the displayed family contains no sets. The module includes the empty-index obstruction.

### Theorem 19.59

[Lean statement](Ch19/Theorem_19_79.lean) · The coordinate test for density assumes a nonempty index type. With no coordinates, the test holds vacuously for the empty subset of a singleton, although that subset is not dense. The file includes the counterexample. The general statement uses the image of each projection as its target.

## Choices made in the Lean statements

### Proposition 7.35

[Lean statement](Ch7/Proposition_7_68.lean) · The decomposition-field statements use a nonzero base prime, a Galois action on the integral closure and its compatibility with the embedding into the extension field. These data identify the stabilizer with the decomposition group used in the field tower.

### Lemma 7.39

[Lean statement](Ch7/Lemma_7_75.lean) · The inertia calculation uses the action induced along the algebra tower. The statement records uniqueness of the prime above the given one and identifies the ramification index with the extension degree.

### Corollary 7.76

[Lean statement](Ch7/Corollary_7_157.lean) · The Frobenius comparison assumes that the base prime is nonzero. This makes the prime, residue-field and congruence data used by the proof refer to the same extension.

### Proposition 9.67

[Lean statement](Ch9/Proposition_9_123.lean) · The two quadratic characters and their product are identified by the discriminant data and the prescribed Jacobi-symbol values. The product of two odd characters is even, so imposing odd parity on all three would make the hypotheses inconsistent.

### Proposition 12.21

[Lean statement](Ch12/Remark_12_45.lean) · The Herbrand quotient of the local unit group is computed with the base field and the Galois group of the extension specified. This fixes which group acts on the units.

### Lemma 14.3

[Lean statement](Ch14/Lemma_14_13.lean) · The quotient map and its bijectivity statement share the finite cyclic Galois extension assumptions of the local norm isomorphism. Membership in a product of two subgroups is expressed by a factorization with one element in each subgroup.

### Lemma 15.5

[Lean statement](Ch15/Remark_15_11.lean) · Transport on ideal classes is specified on representatives. The dual transport is specified by pullback of character values. These conditions determine the maps that occur in the two commutative diagrams.

### Proposition 18.58

[Lean statement](Ch18/Proposition_18_112.lean) · The direct-sum argument relates the characters and the corresponding Euler factors. The product identity uses the domain of absolute convergence. The abstract interface keeps the compatibility data with the represented characters explicit.

### Proposition 18.59

[Lean statement](Ch18/Proposition_18_114.lean) · The proof compares inertia invariants and Frobenius under restriction, allowing independent choices of primes above a base prime. The hypotheses on normalized value families specify the compatibility used by inflation. The comparison does not establish a separate general normalization theorem.

### Corollary 18.78

[Lean statement](Ch18/Corollary_18_148.lean) · The supporting membership criterion for the construction in 18.8 uses the linear span of the union of invariant submodules. This distinction is needed to add orbit sums from different subgroups.

### Proposition 20.31

[Lean statement](Ch20/Proposition_20_66.lean) · The fixed-point identifications for adèles and idèles use the action induced by field automorphisms. The canonical construction proves the fixed-point equalities from the extension data.

## How to read multipart results

- [Lemma 4.17](Ch4/Lemma_4_36.lean) and [Theorem 4.18](Ch4/Theorem_4_37.lean) are stated for a quadratic field with a complex embedding. The statements cover both real and imaginary quadratic fields. The three lattice and discriminant claims in 4.17 form one conjunction.
- [Proposition 7.58](Ch7/Proposition_7_116.lean) gives a multiplicative equivalence with the image of the inertia coordinate map. The [kernel calculation](Ch7/Proposition_7_116_Coordinate.lean) is a separate theorem.
- [Proposition 13.31](Ch13/Proposition_13_61.lean) collects four subgroup inclusions. The proofs are split among the modules for [extension](Ch13/Proposition_13_61_InducedExtension.lean), [unit norms](Ch13/Proposition_13_61_NormSubgroup.lean) and [relative norms](Ch13/Proposition_13_63_RelativeNorm.lean).
- [Proposition 15.63](Ch15/Proposition_15_103.lean) provides a named alias for the [transfer identity](Ch15/Exercise_15_98.lean).

## Names used by the combined import

- [Proposition 1.41](Ch1/Proposition_1_88.lean) uses `NumberField.discr_eq_relIndex_sq_mul_discr_of_lattices` for nested lattices. [Theorem 1.43](Ch1/Theorem_1_94.lean) keeps `NumberField.discr_eq_index_sq_mul_discr` for the index in the ring of integers.
- The [factorization exponent](Ch2/Definition_2_23.lean) is `idealFactorizationExponent`, a natural number for a nonzero ideal. The [multiplicative valuation](Ch6/Proposition_6_41_IdealValuation.lean) is `idealValuation`.
- The [filtration at a prime](Ch17/Corollary_17_78_RamificationGroup.lean) uses `primeRamificationGroupAt` with an integer index. The [real-indexed filtration](Ch17/Proposition_17_24_RealIndex.lean) uses `ramificationGroupAt`.

## Code attribution

Yankun Wang (王彦焜, [@yankunwang1028](https://github.com/yankunwang1028)) is responsible for the project-local Lean code and adaptations. The following files retain the upstream authors and notices for material adapted from [mathlib v4.32.0](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997).

| Project file | Upstream source | Upstream authors |
| --- | --- | --- |
| [`Ch2.Lemma_2_69`](Ch2/Lemma_2_69.lean) | [`Mathlib.RingTheory.DedekindDomain.Ideal.Basic`](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/RingTheory/DedekindDomain/Ideal/Basic.lean) | Kenji Nakagawa, Anne Baanen, Filippo A. E. Nuccio |
| [`Ch11.Theorem_11_38`](Ch11/Theorem_11_38.lean) | [`Mathlib.RingTheory.Henselian`](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/RingTheory/Henselian.lean) | Johan Commelin |
| [`Ch20.Proposition_20_29`](Ch20/Proposition_20_29.lean) | [`Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody`](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/ConvexBody.lean) | Xavier Roblot |
| [`ReasLib.NumberTheory.NumberField.Ideal.CountingScale`](ReasLib/NumberTheory/NumberField/Ideal/CountingScale.lean) | [`Mathlib.NumberTheory.NumberField.Ideal.Asymptotics`](https://github.com/leanprover-community/mathlib4/blob/81a5d257c8e410db227a6665ed08f64fea08e997/Mathlib/NumberTheory/NumberField/Ideal/Asymptotics.lean) | Xavier Roblot |

[Return to the project README](README.md)
