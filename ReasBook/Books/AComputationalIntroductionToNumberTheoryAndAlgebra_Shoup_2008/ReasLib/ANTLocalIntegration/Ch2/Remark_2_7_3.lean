/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_2

/-!
# Remark 2.7.3: `α ^ k = 1` for the multiplicative order

Source (Shoup, §2.7 "Euler's theorem and Fermat's little theorem", printed page 33):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 51.




Here `k` is the multiplicative order of `α`, the smallest positive integer with `α ^ k = α ^ i`
for some `i = 0, …, k - 1`; the source's predicate is `IsMultOrder` from Definition 2.7.1, which
is identified there with mathlib's `orderOf`. The residue group `Z*_n` is `(ZMod n)ˣ` and its
residue-class reading uses `residueOrder` from Definition 2.7.2. The cancel-and-contradict
argument is not formalized here: this is the statement stage, so proof bodies are `sorry`.
-/

public section

-- Canonical reuse (not restated): mathlib owns the return-to-one fact and the minimality
-- characterization of the multiplicative order underlying the remark.
#check @pow_orderOf_eq_one
#check @orderOf_eq_iff

/-- Remark 2.7.3: if `k` is the multiplicative order of `α` (the smallest positive exponent at
which the power sequence `1, α, α ^ 2, …` repeats, `α ^ k = α ^ i` with `i < k`), then
`α ^ k = 1`. -/
theorem multOrder_pow_eq_one {G : Type u} [Group G] {α : G} {k : ℕ} (h : IsMultOrder α k) :
    α ^ k = 1 :=
  sorry

/-- Residue-class specialization of the main statement: for a unit residue `a` modulo `n` (the
formal reading of `gcd(a, n) = 1`), the power at the multiplicative order `residueOrder n a ha`
is `1` in `ZMod n`, mirroring the source's unit-group case `α ∈ Z*_n`. -/
theorem residueOrder_pow_eq_one (n : ℕ) (a : ZMod n) (ha : IsUnit a) :
    a ^ residueOrder n a ha = 1 :=
  sorry
