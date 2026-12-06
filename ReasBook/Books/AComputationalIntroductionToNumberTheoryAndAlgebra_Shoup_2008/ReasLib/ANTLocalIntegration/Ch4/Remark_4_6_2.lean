/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_2_ErrorTerm
public import Mathlib.Data.Int.ModEq

/-!
# Remark 4.6.2 (source §4.6): by-products of the extended Euclidean algorithm

Source passage (Shoup, §4.6, printed p.90), immediately before Theorem 4.9:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 108.





The remark introduces no new numbered result: it makes precise that the reconstruction output is
*read off* the table `EEA(n, b) = (r i, s i, t i)_{i}` at the threshold index, and the exact content
it points to is Theorem 4.9 (stated right after this passage). The project already owns the table
as `ReconstructionState (n, b)` in `Ch4.Exercise_4_7_2_ErrorTerm`, and the read-off values
`r' := r j`, `s' := s j`, `t' := t j` as `RationalRecoveryAlgorithm.s'` / `.t'` in
`Ch4.Algorithm_4_7_2`.

This item therefore adds only thin, reusable bridge API over those owners:

* `IsThreshold S rStar j` — the source's "`j` is the smallest index such that `r j ≤ r*`", the
  selection rule of Theorem 4.9 (the minimality is part of the by-product, so it is not weakened).
* `byProducts S j = (S.r j, S.s j, S.t j)` — the concrete data `(r', s', t')` read off the table.
* the by-product specification lemmas: the congruence `r' ≡ b * t' (mod n)`, the bound `r' ≤ r*`,
  and the reconstruction statement that the by-product is the source's `(r', t')` up to a common
  scale `q`.
* the companion bridge `byProducts_value_eq_convergent`, tying `-s' / t'` to the existing
  `convergent` owner.

Only the `Prop` valued assertions are deferred with `sorry`; the by-product data itself is
concrete. No cost/complexity model is introduced (the source's "efficiently" is qualitative and
the `O(len M)` budget belongs to the surrounding prose of §4.6.1, not to this remark).
-/

public section

namespace RationalReconstruction

variable {n b : ℕ}

/-- The source's selection rule for the by-product index: `j` is the *smallest* index with
`r j ≤ r*`. This is Theorem 4.9's definition of `j` (the minimality clause is part of the source's
statement, so it is kept rather than replaced by "some index"). It is the reusable predicate form
of the `r_j_le` / `j_min` fields already carried by `RationalRecoveryAlgorithm`. -/
def IsThreshold (S : ReconstructionState n b) (rStar : ℤ) (j : ℕ) : Prop :=
  S.r j ≤ rStar ∧ ∀ m, S.r m ≤ rStar → j ≤ m

/-- The source's "natural by-products" of the algorithm: the values `(r', s', t')` read off the
table `EEA(n, b)` at the threshold index, `byProducts S j = (S.r j, S.s j, S.t j)`. This is
concrete data (a triple of integers), matching the source's `r' := r j`, `s' := s j`, `t' := t j`
and the projections `RationalRecoveryAlgorithm.s'` / `.t'`. -/
def byProducts (S : ReconstructionState n b) (j : ℕ) : ℤ × ℤ × ℤ :=
  (S.r j, S.s j, S.t j)

/-- The defining projection of `byProducts`: the first component is `r' = r j`, the second is
`s' = s j`, and the third is `t' = t j`. -/
theorem byProducts_spec (S : ReconstructionState n b) (j : ℕ) :
    (byProducts S j).1 = S.r j ∧ (byProducts S j).2.1 = S.s j ∧ (byProducts S j).2.2 = S.t j :=
  sorry

/-- The by-product congruence (4.11) of the source: the reconstructed remainder satisfies
`r' ≡ b * t' (mod n)`. It is a direct consequence of the table's Bézout identity
`r i = n * s i + b * t i` at the threshold index, and matches the project's existing
`modEq_identity`. -/
theorem byProducts_congruence (S : ReconstructionState n b) (j : ℕ) :
    Int.ModEq (n : ℤ) (S.r j) ((b : ℤ) * S.t j) :=
  sorry

/-- By-product specification (bounds), Theorem 4.9 clause: if `j` is the threshold index for `r*`
and `r*` is positive, the by-product remainder meets the bound, `r' = r j ≤ r*`. This is the
`r' ≤ r*` half of the source's (4.8); the minimality is carried by `IsThreshold`. -/
theorem byProducts_bound (S : ReconstructionState n b) {rStar : ℤ} {j : ℕ}
    (hj : IsThreshold S rStar j) (hpos : 0 < rStar) :
    S.r j ≤ rStar :=
  sorry

/-- By-product read-off of the rational reconstruction problem (Theorem 4.9 of the source): the
desired values `r'`, `t'` are literally the by-products `r j`, `t j` read off the table at the
threshold index. Given the source's Theorem 4.9 hypotheses on a competing pair `(r, s, t)` — the
same table identity `r = n * s + b * t`, the bounds `|r| ≤ r*`, `0 < |t| ≤ t*`, and
`n > 2 * r* * t*` — the pair `(r, s, t)` is a common integer multiple `q ≠ 0` of the by-product
`(r j, s j, t j)`, so `r / t = r j / t j` (the congruence-stepped conclusion of Theorem 4.9(ii)).
This records that `(r', t')` are by-products rather than separately searched values. -/
theorem byProducts_reconstruction (S : ReconstructionState n b) (hS : S.IsSourceTrace)
    {r s t rStar tStar : ℤ} {j : ℕ}
    (hj : IsThreshold S rStar j) (hrStar : 0 ≤ rStar)
    (h_bezout : r = (n : ℤ) * s + (b : ℤ) * t)
    (hr : r.natAbs ≤ rStar.natAbs) (ht_pos : 0 < t.natAbs) (ht : t.natAbs ≤ tStar.natAbs)
    (hbig : 2 * rStar.natAbs * tStar.natAbs < (n : ℤ).natAbs) :
    ∃ q : ℤ, q ≠ 0 ∧ r = S.r j * q ∧ s = S.s j * q ∧ t = S.t j * q :=
  sorry

/-- The reuse bridge to the existing convergent owner: the by-product quotient `-s' / t'` is
exactly `convergent S j`, so downstream correctness statements (`algorithm_4_7_2_correct`) can
consume the by-product through the already-named rational owner instead of re-deriving it. -/
theorem byProducts_value_eq_convergent (S : ReconstructionState n b) (j : ℕ) :
    Rat.divInt (-(S.s j)) (S.t j) = convergent S j :=
  sorry

end RationalReconstruction

end
