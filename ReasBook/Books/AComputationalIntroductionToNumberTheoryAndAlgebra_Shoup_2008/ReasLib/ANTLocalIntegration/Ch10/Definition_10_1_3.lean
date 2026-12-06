/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_1_3_Carmichael

/-!
# Definition 10.1.3 (source §10.2): Carmichael numbers

Source (Shoup, §10.2, Definition 10.1.3): there are odd composite numbers `n` with
`Lₙ = Zₙ*`, where `Lₙ = Ch10.fermatSet n` is the §10.2 Fermat set. Such numbers are called
*Carmichael numbers*; the smallest is `561 = 3 · 11 · 17`.

This source-facing file carries the labelled entry for `Definition 10.1.3`. The source-faithful
predicate and its reusable companions are owned by the imported foundation module
`Ch10.Definition_10_1_3_Carmichael`; here the label docstring is attached to the source's three
read-off clauses: the definitional normal form (`(1)`), the smallest-example datum
`IsCarmichael 561` (`(2)`), and its factorization `561 = 3 · 11 · 17` (`(3)`).
-/

public section

namespace Ch10

/-- **Definition 10.1.3 (1).** A natural number `n` is a *Carmichael number* when it is an odd
composite number with `Lₙ = Zₙ*`: `n` is odd, `1 < n` and `n` is not prime, and the Fermat set
`Lₙ = fermatSet n` equals the unit group `Zₙ* = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n))`.
The smallest such number is `561 = 3 · 11 · 17`. -/
theorem isCarmichael_def_of (n : ℕ) :
    Ch10.IsCarmichael n ↔
      Odd n ∧ ¬ n.Prime ∧ 1 < n ∧
        fermatSet n = Set.range (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) :=
  Ch10.isCarmichael_def n

/-- Definition 10.1.3 (2). The smallest Carmichael number: `561` is Carmichael, matching the
source's `561 = 3 · 11 · 17`. -/
theorem isCarmichael_561_of : Ch10.IsCarmichael 561 :=
  Ch10.isCarmichael_561

/-- Definition 10.1.3 (3). The factorization of the smallest Carmichael number:
`561 = 3 · 11 · 17`, the source's explicit value. -/
theorem factor_561_of : 561 = 3 * 11 * 17 :=
  Ch10.factor_561

theorem isCarmichael_minimal_561 {n : ℕ} (hn : Ch10.IsCarmichael n) : 561 ≤ n := by
  sorry

end Ch10
