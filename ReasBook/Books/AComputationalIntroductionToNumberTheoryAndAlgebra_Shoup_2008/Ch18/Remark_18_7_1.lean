/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

/-!
# Remark 18.7.1

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 526.





Source (Shoup, §18.7 "Notes").

This is a bibliographic and historical note: it names no algorithm definition, no cost estimate,
and no precise relation between the cited procedure and Euclid's algorithm. It is recorded here as
informal prose only. The project notions the remark refers to are
`LinearlyGenerated.IsLinearlyGenerated` (Definition 18.1.1, in `Ch18/Definition_18_1_1.lean`),
the minimal polynomial `GeneratingPolynomial.IsMinimalPolynomial` (Algorithm MP, §18.3, in
`Ch18/Theorem_18_3_3_AlgorithmMP.lean`), and the canonical generator
`Polynomial.annIdealGenerator F (GeneratingPolynomial.sequenceShift ...)` studied in
Definition 18.1.3 (`Ch18/Definition_18_1_3.lean`); no claim about them is asserted by this item.
-/

/- Remark 18.7.1 — bibliographic note only. The cited algorithm, its "similar complexity"
comparison with §18.2, and the connection to Euclid's algorithm are not given precise
mathematical content in the source, so no declaration is introduced. The canonical owners of
the referenced notions are checked below. -/

#check (LinearlyGenerated.IsLinearlyGenerated :
  (F : Type) → [Field F] → {V : Type} → [AddCommGroup V] → [Module F V] →
    (ℕ → V) → Prop)
#check (GeneratingPolynomial.IsMinimalPolynomial :
  {F : Type} → {V : Type} → [Field F] → [AddCommGroup V] → [Module F V] →
    (ℕ → V) → Polynomial F → Prop)
#check (GeneratingPolynomial.sequenceShift :
  {F : Type} → {V : Type} → [Field F] → [AddCommGroup V] → [Module F V] →
    (ℕ → V) →ₗ[F] (ℕ → V))
#check (Polynomial.annIdealGenerator :
  (𝕜 : Type) → {A : Type} → [Field 𝕜] → [Ring A] → [Algebra 𝕜 A] → A → Polynomial 𝕜)
